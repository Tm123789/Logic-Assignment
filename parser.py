"""
parser.py
=========
A hand-written tokeniser + recursive-descent parser for the TPTP FOF
(First-Order Form) input format.
 
Supported TPTP constructs
--------------------------
  fof(name, role, formula).
 
  Roles recognised: axiom, hypothesis, assumption, conjecture,
                    negated_conjecture, plain, unknown
 
  Connectives (highest to lowest precedence):
    ~  (negation, unary)
    &  (conjunction, left-associative)
    |  (disjunction, left-associative)
    =>  (implication, right-associative)
    <=  (reverse implication)
    <=> (biconditional)
    <~> (exclusive-or / NIFF)
    ~|  (NOR)
    ~&  (NAND)
 
  Quantifiers:
    ![X, Y]: formula   (universal)
    ?[X, Y]: formula   (existential)
 
  Terms:
    UPPER_WORD              → Var
    lower_word or integer   → Const (if no args)
    lower_word(args)        → Func
    'single-quoted string'  → Const (treated as a constant name)
 
  Equality / Disequality:
    s = t   → Atom('equal',  (s, t))
    s != t  → Not(Atom('equal', (s, t)))
 
  Comments: % line comments and /* block comments */ are stripped.
 
Usage
-----
  from parser import parse_tptp_file, parse_tptp_formula
 
  # Returns list of (name, role, Formula)
  problems = parse_tptp_file("problem.p")
 
  # Parse a single formula string directly
  f = parse_tptp_formula("![X]: (p(X) => q(X))")
"""

from __future__ import annotations
import re
from typing import List, Optional, Tuple

from formula import (
    Atom, Bot, Const, Exists, Formula, Forall, 
    Func, Implies, Not, And, Or, Term, Top, Var,
)

#==========
#tokeniser
#==========

#order matters: longer / more specific patterns must come first
_TOKEN_SPEC: List[Tuple[str, str]] = [
    ("COMMENT_LINE",   r'%[^\n]*'),
    ("COMMENT_BLOCK",  r'/\*.*?\*/'),
    ("IFF",            r'<=>'),
    ("NIFF",           r'<~>'),
    ("NOR",            r'~\|'),
    ("NAND",           r'~&'),
    ("IMP",            r'=>'),
    ("REVIMP",         r'<='),
    ("NEQ",            r'!='),
    ("EQ",             r'='),
    ("AND",            r'&'),
    ("OR",             r'\|'),
    ("NOT",            r'~'),
    ("FORALL",         r'!'),
    ("EXISTS",         r'\?'),
    ("LPAREN",         r'\('),
    ("RPAREN",         r'\)'),
    ("LBRACKET",       r'\['),
    ("RBRACKET",       r'\]'),
    ("COMMA",          r','),
    ("DOT",            r'\.'),
    ("COLON",          r':'),
    ("UPPER_WORD",     r'[A-Z_][a-zA-Z0-9_]*'),
    ("LOWER_WORD",     r'[a-z][a-zA-Z0-9_]*'),
    ("INTEGER",        r'[0-9]+'),
    ("SINGLE_QUOTED",  r"'(?:[^'\\]|\\.)*'"),
    ("DOUBLE_QUOTED",  r'"(?:[^"\\]|\\.)*"'),
    ("WHITESPACE",     r'\s+'),
    ("MISMATCH",       r'.'),          # catch-all for error reporting
]

_MASTER_RE = re.compile(
    '|'.join(f'(?P<{name}>{pattern})' for name, pattern in _TOKEN_SPEC),
    re.DOTALL,
)

Token = Tuple[str,str] #(type, value)

def _tokenise(text: str) -> List[Token]:
    tokens: List[Token] = []
    for m in _MASTER_RE.finditer(text):
        kind = m.lastgroup
        value = m.group()
        if kind in ("WHITESPACE", "COMMENT_LINE", "COMMENT_BLOCK"):
            continue
        if kind == "MISMATCH":
            raise SyntaxError(f"Unexpected character: {value!r}")
        tokens.append((kind, value))
    return tokens

#==========
#recursive-descent parser
#==========

class _Parser:
    """Stateful parser that consumes a token list"""
    def __init__(self, tokens: List[Token]) -> None:
        self._tokens = tokens
        self._pos = 0
    
    #----- token stream helpers -----
    def _peek(self) -> Optional[Token]:
        if self._pos < len(self._tokens):
            return self._tokens[self._pos]
        return None
    
    def _peek_kind(self) -> Optional[str]:
        t = self._peek()
        return t[0] if t else None
    
    def _peek_value(self) -> Optional [str]:
        t = self._peek()
        return t[1] if t else None
    
    def _consume(self, expected_kind: str = None) -> Token:
        t = self._peek()
        if t is None:
            raise SyntaxError("Unexpected end of input")
        if expected_kind and t[0] != expected_kind:
            raise SyntaxError(
                f"Expected {expected_kind} but got {t[0]}={t[1]!r}"
            )
        self._pos += 1
        return t
    
    def _consume_word(self) -> str:
        """Consume any work-like token and retrun its value"""
        k = self._peek_kind()
        if k in ("LOWER_WORD", "UPPER_WORD", "INTEGER", "SINGLE_QUOTED"):
            return self._consume()[1].strip("'")
        raise SyntaxError(f"Expected a work token, got {self._peek()}")
    
    #----- top level -----
    def parse_file(self) -> List[Tuple[str, str, Formula]]:
        """Parse a full TPTP file. Returns list of (name, role, formula)"""
        results = []
        while self._peek() is not None:
            entry = self._parse_annotation()
            if entry is not None:
                results.append(entry)
        return results
    
    def _parse_annotation(self) -> Optional[Tuple[str, str, Formula]]:
        """Parse one fof(...). annotataion"""
        kind_tok = self._peek_kind()

        #skip anything that isn't 'fof' (e.g. 'include', 'cnf', 'tff', ...)
        if kind_tok != "LOWER_WORD" or self._peek_value() != "fof":
            #skip tokens until we hit the next DOT or EOF
            while self._peek() and self._peek_kind() != "DOT":
                self._consume()
            if self._peek_kind() == "DOT":
                self._consume("DOT")
            return None
        
        self._consume("LOWER_WORD") #'fof
        self._consume("LPAREN")
        name = self._consume_word()
        self._consume("COMMA")
        role = self._consume_word()
        self._consume("COMMA")
        formula = self._parse_formula()
        #there may be optional annotations after formula; skip tp ')'
        depth = 1 
        while self._peek() and depth > 0:
            k = self._peek_kind()
            if k == "LPAREN":
                depth += 1
            elif k == "RPAREN":
                depth -= 1
                if depth == 0:
                    break
            self._consume()
        self._consume("RPAREN")
        self._consume("DOT")
        return (name, role, formula)
    
    #----- formula grammar -----
    #precedence (low → high):
    #   binary non-assoc: <=>, <~>, ~|, ~&, =>, <=
    #   |  (disjunction)
    #   &  (conjunction)
    #   ~  (negation, unary)
    #   quantifiers, atoms, parens

    def _parse_formula(self) -> Formula:
        """Parse a full formula (lowest precedecne entry point)"""
        lhs = self._parse_or()
        k = self._peek_kind()
        if k == "IFF":
            self._consume("IFF")
            rhs = self._parse_or()
            return And(Implies(lhs, rhs), Implies(rhs, lhs))
        if k == "NIFF":
            self._consume("NIFF")
            rhs = self._parse_or()
            equiv = And(Implies(lhs, rhs), Implies(rhs, lhs))
            return Not(equiv)
        if k == "NOR":
            self._consume("NOR")
            rhs = self._parse_or()
            return Not(Or(lhs, rhs))
        if k == "NAND":
            self._consume("NAND")
            rhs = self._parse_or()
            return Not(And(lhs, rhs))
        if k == "IMP":
            self._consume("IMP")
            rhs = self._parse_formula()
            return Implies(lhs, rhs)
        if k == "REVIMP":
            self._consume("REVIMP")
            rhs = self._parse_or()
            return Implies(rhs, lhs)
        return lhs
    
    def _parse_or(self) -> Formula:
        lhs = self._parse_and()
        while self._peek_kind() == "OR":
            self._consume("OR")
            rhs = self._parse_and()
            lhs = Or(lhs, rhs)
        return lhs
    
    def _parse_and(self) -> Formula:
        lhs = self._parse_unitary()
        while self._peek_kind() == "AND":
            self._consume("AND")
            rhs = self._parse_unitary()
            lhs = And(lhs, rhs)
        return lhs
    
    def _parse_unitary(self) -> Formula:
        k = self._peek_kind()

        #negation
        if k == "NOT":
            self._consume("NOT")
            return Not(self._parse_unitary())
        
        #universal quantitifer ![X,Y]: formula
        if k == "FORALL":
            self._consume("FORALL")
            self._consume("LBRACKET")
            var_names = self._parse_var_list()
            self._consume("RBRACKET")
            self._consume("COLON")
            body = self._parse_unitary()
            #build nested Forall nodes right-to-left
            for v in reversed(var_names):
                body = Forall(v, body)
            return body
        
        #existential quantifier ?[X,Y]: formula
        if k == "EXISTS":
            self._consume("EXISTS")
            self._consume("LBRACKET")
            var_names = self._parse_var_list()
            self._consume("RBRACKET")
            self._consume("COLON")
            body = self._parse_unitary()
            for v in reversed(var_names):
                body = Exists(v, body)
            return body
        
        #parenthesised formula
        if k == "LPAREN":
            self._consume("LPAREN")
            f = self._parse_formula()
            self._consume("RPAREN")
            return f
        
        #atom or term-level equality
        return self._parse_atomic()
    
    def _parse_var_list(self) -> List[str]:
        names = []
        names.append(self._consume("UPPER_WORD")[1])
        while self._peek_kind() == "COMMA":
            self._consume("COMMA")
            names.append(self._consume("UPPER_WORD")[1])
        return names
    
    def _parse_atomic(self) -> Formula:
        t1 = self._parse_term()

        if self._peek_kind() == "EQ":
            self._consume("EQ")
            t2 = self._parse_term()
            return Atom("equal", (t1, t2))
        
        if self._peek_kind() == "NEQ":
            self._consume("NEQ")
            t2 = self._parse_term()
            return Not(Atom("equal", (t1, t2)))
        
        if isinstance(t1, Const):
            return Atom(t1.name, ())
        if isinstance(t1, Func):
            return Atom(t1.name, t1.args)
        if isinstance(t1, Var):
            return Atom(t1.name, ())
        raise SyntaxError(f"Expected atom but got {t1}")
        
    #----- term grammar -----
    def _parse_term(self) -> Term:
        k = self._peek_kind()

        if k == "UPPER_WORD":
            name = self._consume("UPPER_WORD")[1]
            return Var(name)
        
        if k in ("LOWER_WORD", "INTEGER", "SINGLE_QUOTED"):
            name = self._consume_word()
            if self._peek_kind() == "LPAREN":
                self._consume("LPAREN")
                args = self._parse_term_list()
                self._consume("RPAREN")
                return Func(name, tuple(args))
            return Const(name)
        
        raise SyntaxError(
            f"Expected term but got {self._peek_kind()}={self._peek_value()!r}"
        )
    
    def _parse_term_list(self) -> List[Term]:
        terms = [self._parse_term()]
        while self._peek_kind() == "COMMA":
            self._consume("COMMA")
            terms.append(self._parse_term())
        return terms

#==========
#public api
#==========
def parse_tptp_file(path: str) -> List[Tuple[str, str, Formula]]:
    """Read a TPTP file and return a list of (name, role, formula) triples.
 
    Roles of interest:
      'conjecture'           the goal to be proved
      'axiom' / 'hypothesis' background facts added to the antecedent
    """
    with open(path, encoding="utf-8") as f:
        text = f.read()
    tokens = _tokenise(text)
    parser = _Parser(tokens)
    return parser.parse_file()

def parse_tptp_formula(text: str) -> Formula:
    """Parse a single formula string (not a full annotation).
    Useful for quick tests from the REPL"""
    tokens = _tokenise(text)
    parser = _Parser(tokens)
    return parser._parse_formula()

def extract_problem(
    annotations: List[Tuple[str, str, Formula]]
) -> Tuple[List[Formula], Optional[Formula]]:
    """Split a parsed TPTP file into (axioms, conjecture).
 
    Returns
    -------
    axioms     : list of formulas with role axiom/hypothesis/assumption
    conjecture : the single conjecture formula, or None if absent
    """
    axiom_roles = {"axiom", "hypothesis", "assumption", "plain"}
    axioms: List[Formula] = []
    conjecture: Optional[Formula] = None

    for _name, role, formula in annotations:
        if role in axiom_roles:
            axioms.append(formula)
        elif role == "conjecture":
            conjecture = formula
        elif role == "negated_conjecture":
            # A negated conjecture means we need to prove ¬formula is
            # unsatisfiable, i.e. formula itself is valid.
            conjecture = Not(formula)
    
    return axioms, conjecture