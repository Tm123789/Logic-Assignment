"""
formula.py
==========
Defines the abstract syntax tree (AST) for first-order logic terms and formulas. Every node is 
an *immutable* frozen dataclass so objects can be used as dictionary keys and stored in sets 
(needed for the visited-sequent optimisation in the improved prover).

terms
----------
Var(name)        - a logical variable (UPPERCASE in TPTP, e.g. X, Y)
Const(name)      - a 0-ary function/constant (lowercase, e.g. a, b)
Func(name, args) - a function implication f(t1, ..., tn)

formualas
----------
atom(predicate, args) - atomic formula P(t1, ..., tn); equality uses 'equal'
top                   - ⊤ (truth)
bottom                - ⊥ (falisty)
not(formula)          - ¬A
and(left, right)      - A ∧ B
or(left, right)       - A ∨ B
implies(left, right)  - A → B
forall(var, formula)  - ∀x.A
exists(var, formula)  - ∃x.A


""" 

from __future__ import annotations
from dataclasses import dataclass
from typing import FrozenSet, List, Set, Tuple, Union

#==========
#terms
#==========

@dataclass(frozen=True)
class Var:
    """A logical variable - uppercase in TPTP (X, Y, Foo)."""
    name: str

    def __str__(self) -> str:
        return self.name

@dataclass(frozen=True)
class Const:
    """A constant (nullary function symbol) - lowercase in TPTP (a, b, c)."""
    name:str

    def __str__(self) -> str:
        return self.name

@dataclass(frozen=True)
class Func:
    """A function application f(t1, ..., tn). args is a tuple of terms"""
    name: str
    args: Tuple[Term, ...]

    def __str__(self) -> str:
        return f"{self.name}({', '.join(str(a) for a in self.args)})"
    
#union type alias used throughout the codebase
Term = Union[Var, Const, Func]

#==========
#formulas
#==========

@dataclass(frozen=True)
class Atom: 
    """Atomic formula P(t1,...,tn).  No args → propositional atom."""
    predicate: str
    args: Tuple[Term, ...]

    def __str__(self) -> str:
        if not self.args:
            return self.predicate
        return f"{self.predicate}({', '.join(str(a) for a in self.args)})"
    
@dataclass(frozen=True)
class Top:
    """⊤ (truth / tautology)."""
    def __str__(self) -> str:
        return "⊤"

@dataclass(frozen=True)
class Bot:
    """⊥ (falsity / contradiction)."""
    def __str__(self) -> str:
        return "⊥"
    
@dataclass(frozen=True)
class Not:
    """¬A"""
    formula: Formula

    def __str__(self) -> str:
        return f"¬({self.formula})"
    
@dataclass(frozen=True)
class And:
    """A ∧ B"""
    left: Formula
    right: Formula

    def __str__(self) -> str:
        return f"({self.left} ∧ {self.right})"

@dataclass(frozen=True)
class Or:
    """A ∨ B"""
    left: Formula
    right: Formula

    def __str__(self) -> str:
        return f"({self.left} ∨ {self.right})"

@dataclass(frozen=True)
class Implies:
    """A → B"""
    left: Formula
    right: Formula

    def __str__(self) -> str:
        return f"({self.left} → {self.right})"

@dataclass(frozen=True)
class Forall:
    """∀x.A   universally quantified formula."""
    var:str #name of the varible name
    formula: Formula

    def __str__(self) -> str:
        return f"∀{self.var}.({self.formula})"

@dataclass(frozen=True)
class Exists:
    """∃x.A   existentially quantified formula."""
    var: str
    formula: Formula

    def __str__(self) -> str:
        return f"∃{self.var}.({self.formula})"

#union type alias for all formula nodes
Formula = Union[Atom, Top, Bot, Not, And, Or, Implies, Forall, Exists]

#==========
#substitution helpers
#==========

def subst_term(term: Term, var: str, replacement: Term) -> Term:
    """Replace every free occurrence of variable *var* in *term* with
    *replacement*.  Returns a new Term (original is unchanged)."""
    if isinstance(term, Var):
        return replacement if term.name == var else term
    if isinstance(term, Const): 
        return term
    if isinstance(term, Func):
        return Func(term.name,
                    tuple(subst_term(a, var, replacement) for a in term.args))
    raise TypeError(f"Unknown term type: {type(term)}")

def subst(formula: Formula, var: str, replacement: Term) -> Formula:
    """Replace every free occurrence of variable *var* in *formula* with
    *replacement*.  Correctly handles bound-variable shadowing (if *var* is
    re-bound by a quantifier, substitution stops at that scope)."""
    if isinstance(formula, (Top, Bot)):
        return formula
    if isinstance(formula, Atom):
        return Atom(formula.predicate,
                    tuple(subst_term(a, var, replacement) for a in formula.args))
    if isinstance(formula, Not):
        return Not(subst(formula.formula, var, replacement))
    if isinstance(formula, And):
        return And(subst(formula.left, var, replacement),
                   subst(formula.right, var, replacement))
    if isinstance(formula, Or):
        return Or(subst(formula.left, var, replacement),
                  subst(formula.right, var, replacement))
    if isinstance(formula, Implies):
        return Implies(subst(formula.left, var, replacement),
                       subst(formula.right, var, replacement))
    if isinstance(formula, (Forall, Exists)):
        #quantifier re-binds 'formula.var'; don't substitute inside
        if formula.var == var:
            return formula
        inner = subst(formula.formula, var, replacement)
        return type(formula)(formula.var, inner)
    raise TypeError(f"Uknown formula type: {type(formula)}")

#==========
#variable / term collection utilities
#==========

def free_vars_term(term: Term) -> FrozenSet[str]:
    """Return variable names that appear free in *term*."""
    if isinstance(term, Var):
        return frozenset({term.name})
    if isinstance(term, Const):
        return frozenset()
    if isinstance(term, Func):
        result: Set[str] = set()
        for a in term.args:
            result |= free_vars_term(a)
        return frozenset(result)
    raise TypeError(f"Unknown term type: {type(term)}")

def free_vars(formula: Formula) -> FrozenSet[str]:
    """Return the set of free variable names in *formula*."""
    if isinstance(formula, (Top, Bot)):
        return frozenset()
    if isinstance(formula, Atom):
        result: Set[str] = set()
        for a in formula.args:
            result |= free_vars_term(a)
        return frozenset(result)
    if isinstance(formula, Not):
        return free_vars(formula.formula)
    if isinstance(formula, (And, Or, Implies)):
        return free_vars(formula.left) | free_vars(formula.right)
    if isinstance(formula, (Forall, Exists)):
        return free_vars(formula.formula) - {formula.var}
    raise TypeError(f"Unknown formula type: {type(formula)}")

def ground_terms(formula: Formula) -> List[Term]:
    """Collect all non-variable terms (Const and Func) in *formula*.
    Used to populate the pool of candidate terms for ∀L / ∃R instantiation."""
    acc: List[Term] = []
    _collect_terms_formula(formula, acc)
    return acc

def _collect_terms_formula(formula: Formula, acc: List[Term]) -> None:
    if isinstance(formula, (Top, Bot)):
        return
    if isinstance(formula, Atom):
        for a in formula.args:
            _collect_terms_term(a, acc)
    elif isinstance(formula, Not):
        _collect_terms_formula(formula.formula, acc)
    elif isinstance(formula, (And, Or, Implies)): 
        _collect_terms_formula(formula.left, acc)
        _collect_terms_formula(formula.right, acc)
    elif isinstance(formula, (Forall, Exists)):
        _collect_terms_formula(formula.formula, acc)

def _collect_terms_term(term: Term, acc: List[Term]) -> None:
    if isinstance(term, Var):
        return
    if isinstance(term, Const):
        acc.append(term)
    elif isinstance(term, Func):
        acc.append(term)
        for a in term.args:
            _collect_terms_term(a, acc)

def complexity(formula: Formula) -> int:
    """Rough measure of formula size (number of logical connectives).
    Used by the improved prover to prioritise simpler rules first."""
    if isinstance(formula, (Atom, Top, Bot)):
        return 0
    if isinstance(formula, Not):
        return 1 + complexity(formula.formula)
    if isinstance(formula, (And, Or, Implies)):
        return 2 + complexity(formula.left) + complexity(formula.right)
    if isinstance(formula, (Forall, Exists)):
        return 3 + complexity(formula.formula)
    return 0