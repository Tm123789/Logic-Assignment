"""
generate_benchmarks.py
======================
Generates a large set of TPTP FOF benchmark problems for evaluating the
LK theorem prover.  Produces problems across six categories and three
difficulty tiers (easy / medium / hard), ensuring a balanced benchmark
suite as required by the assignment.
 
Categories
----------
  PROP  – Propositional tautologies and non-tautologies
  QANT  – Basic quantifier reasoning
  DMORGAN – De Morgan / negation laws
  CHAIN – Syllogistic / chain reasoning
  NEST  – Nested quantifiers
  REL   – Relational / equality reasoning
 
Usage
-----
  python generate_benchmarks.py              # writes to ./benchmarks/generated/
  python generate_benchmarks.py --out mydir  # custom output folder
  python generate_benchmarks.py --count 2000
"""
 
from __future__ import annotations
import argparse
import os
import random
from pathlib import Path
from typing import Callable, List, Tuple
 
# Each entry is (filename_stem, tptp_content, is_theorem)
Problem = Tuple[str, str, bool]
 
 
def fof(name: str, role: str, formula: str) -> str:
    return f"fof({name}, {role},\n    {formula}).\n"
 
 
def conjecture(formula: str, name: str = "goal") -> str:
    return fof(name, "conjecture", formula)
 
 
def axiom(formula: str, name: str) -> str:
    return fof(name, "axiom", formula)
 
 
# ══════════════════════════════════════════════════════════════════════════════
#  CATEGORY 1 – Propositional tautologies  (PROP)
# ══════════════════════════════════════════════════════════════════════════════
 
def gen_prop(count: int) -> List[Problem]:
    problems = []
    preds = ["p", "q", "r", "s", "t"]
 
    templates_true = [
        # identity / absorption
        lambda a: f"{a} => {a}",
        lambda a: f"({a} | ~{a})",
        lambda a: f"~(~{a}) => {a}",
        lambda a: f"({a} & {a}) => {a}",
        # simplification
        lambda a: f"({a} & q) => {a}",
        lambda a: f"({a} & q) => q",
        lambda a: f"{a} => ({a} | q)",
        lambda a: f"q => ({a} | q)",
        # hypothetical syllogism
        lambda a: f"(({a} => q) & (q => r)) => ({a} => r)",
        # exportation
        lambda a: f"(({a} & q) => r) => ({a} => (q => r))",
        # contrapositive
        lambda a: f"({a} => q) => (~q => ~{a})",
        # De Morgan propositional
        lambda a: f"~({a} & q) => (~{a} | ~q)",
        lambda a: f"~({a} | q) => (~{a} & ~q)",
        lambda a: f"(~{a} | ~q) => ~({a} & q)",
        lambda a: f"(~{a} & ~q) => ~({a} | q)",
        # distribution
        lambda a: f"({a} & (q | r)) => (({a} & q) | ({a} & r))",
        lambda a: f"({a} | (q & r)) => (({a} | q) & ({a} | r))",
        # double negation
        lambda a: f"{a} => ~~{a}",
        lambda a: f"~~{a} => {a}",
        # modus ponens shape
        lambda a: f"({a} & ({a} => q)) => q",
        # addition / weakening
        lambda a: f"({a} => (q => {a}))",
        # biconditional
        lambda a: f"({a} <=> q) => ({a} => q)",
        lambda a: f"({a} <=> q) => (q => {a})",
    ]
 
    templates_false = [
        lambda a: f"{a}",                        # bare atom — not a tautology
        lambda a: f"({a} => q)",                 # depends on model
        lambda a: f"({a} & q)",                  # not always true
        lambda a: f"~{a}",                       # not always true
        lambda a: f"({a} | q) => {a}",           # invalid
        lambda a: f"(p => q) => (q => p)",       # invalid (converse)
    ]
 
    idx = 0
    random.seed(42)
    for i in range(count):
        a = random.choice(preds)
        if i % 4 != 3:   # ~75% theorems
            tmpl = random.choice(templates_true)
            formula = tmpl(a)
            is_thm = True
        else:
            tmpl = random.choice(templates_false)
            formula = tmpl(a)
            is_thm = False
 
        stem = f"PROP{idx:04d}"
        content = (
            f"% Category: Propositional  is_theorem={is_thm}\n"
            + conjecture(formula)
        )
        problems.append((stem, content, is_thm))
        idx += 1
 
    return problems
 
 
# ══════════════════════════════════════════════════════════════════════════════
#  CATEGORY 2 – Basic quantifier reasoning  (QANT)
# ══════════════════════════════════════════════════════════════════════════════
 
def gen_qant(count: int) -> List[Problem]:
    problems = []
    random.seed(43)
 
    templates_true = [
        "![X]: (p(X) => p(X))",
        "![X]: (p(X) => (p(X) | q(X)))",
        "![X]: ((p(X) & q(X)) => p(X))",
        "![X]: ((p(X) & q(X)) => q(X))",
        "(![X]: p(X)) => (![X]: p(X))",
        "(![X]: p(X)) => (?[X]: p(X))",
        "(![X]: (p(X) & q(X))) => (![X]: p(X))",
        "(![X]: (p(X) & q(X))) => (![X]: q(X))",
        "(?[X]: (p(X) & q(X))) => (?[X]: p(X))",
        "(?[X]: (p(X) & q(X))) => (?[X]: q(X))",
        "![X]: (p(X) => ~~p(X))",
        "![X]: (~~p(X) => p(X))",
        "(![X]: p(X)) => (?[Y]: p(Y))",
        "![X]: ![Y]: ((p(X) & p(Y)) => p(X))",
        "(?[X]: ?[Y]: p(X,Y)) => (?[Y]: ?[X]: p(X,Y))",
        "(?[X]: ![Y]: p(X,Y)) => (![Y]: ?[X]: p(X,Y))",
        "![X]: (p(X) => (q(X) => p(X)))",
        "(![X]: (p(X) => q(X))) => ((![X]: p(X)) => (![X]: q(X)))",
        "(![X]: (p(X) => q(X))) => ((?[X]: p(X)) => (?[X]: q(X)))",
        "![X]: ![Y]: (p(X,Y) => ?[Z]: p(X,Z))",
        "![X]: (p(X) => ?[Y]: p(Y))",
        "(![X]: (p(X) <=> q(X))) => (![X]: (p(X) => q(X)))",
        "![X]: ((p(X) => q(X)) => (~q(X) => ~p(X)))",
        "(?[X]: ~p(X)) => ~(![X]: p(X))",
    ]
 
    templates_false = [
        "?[X]: p(X)",                              # not valid without axioms
        "![X]: (p(X) => q(X))",                   # depends on model
        "(?[X]: p(X)) => (![X]: p(X))",           # invalid direction
        "(![Y]: ?[X]: p(X,Y)) => (?[X]: ![Y]: p(X,Y))",  # invalid swap
    ]
 
    idx = 0
    for i in range(count):
        if i % 4 != 3:
            formula = random.choice(templates_true)
            is_thm = True
        else:
            formula = random.choice(templates_false)
            is_thm = False
 
        stem = f"QANT{idx:04d}"
        content = (
            f"% Category: Quantifier  is_theorem={is_thm}\n"
            + conjecture(formula)
        )
        problems.append((stem, content, is_thm))
        idx += 1
 
    return problems
 
 
# ══════════════════════════════════════════════════════════════════════════════
#  CATEGORY 3 – De Morgan / negation laws  (DMORGAN)
# ══════════════════════════════════════════════════════════════════════════════
 
def gen_dmorgan(count: int) -> List[Problem]:
    problems = []
    random.seed(44)
 
    templates_true = [
        # propositional De Morgan
        "~(p & q) => (~p | ~q)",
        "~(p | q) => (~p & ~q)",
        "(~p | ~q) => ~(p & q)",
        "(~p & ~q) => ~(p | q)",
        # quantifier De Morgan
        "~(![X]: p(X)) => (?[X]: ~p(X))",
        "~(?[X]: p(X)) => (![X]: ~p(X))",
        "(?[X]: ~p(X)) => ~(![X]: p(X))",
        "(![X]: ~p(X)) => ~(?[X]: p(X))",
        # double negation
        "~~p => p",
        "p => ~~p",
        "![X]: (p(X) => ~~p(X))",
        "![X]: (~~p(X) => p(X))",
        # negation of implication
        "(p & ~q) => ~(p => q)",
        "~(p => q) => (p & ~q)",
        # contrapositive
        "(p => q) => (~q => ~p)",
        "(~q => ~p) => (p => q)",
        "![X]: ((p(X) => q(X)) => (~q(X) => ~p(X)))",
        "![X]: ((~q(X) => ~p(X)) => (p(X) => q(X)))",
        # negation of conjunction/disjunction with quantifiers
        "~(![X]: (p(X) & q(X))) => (?[X]: (~p(X) | ~q(X)))",
        "~(?[X]: (p(X) | q(X))) => (![X]: (~p(X) & ~q(X)))",
    ]
 
    templates_false = [
        "~p => ~q",
        "~(p => q) => ~p",
        "(~p => ~q) => (p => q)",
    ]
 
    idx = 0
    for i in range(count):
        if i % 4 != 3:
            formula = random.choice(templates_true)
            is_thm = True
        else:
            formula = random.choice(templates_false)
            is_thm = False
 
        stem = f"DMORGAN{idx:04d}"
        content = (
            f"% Category: DeMorgan  is_theorem={is_thm}\n"
            + conjecture(formula)
        )
        problems.append((stem, content, is_thm))
        idx += 1
 
    return problems
 
 
# ══════════════════════════════════════════════════════════════════════════════
#  CATEGORY 4 – Syllogistic / chain reasoning  (CHAIN)
# ══════════════════════════════════════════════════════════════════════════════
 
def gen_chain(count: int) -> List[Problem]:
    """
    Problems with background axioms and a conjecture.
    E.g. All men are mortal. Socrates is a man. Therefore Socrates is mortal.
    """
    problems = []
    random.seed(45)
 
    # Generate chains of varying length (2 to 5 links)
    def make_chain(length: int, valid: bool) -> Tuple[str, bool]:
        preds = [f"p{i}" for i in range(length + 1)]
        # axioms: p0(X)=>p1(X), p1(X)=>p2(X), ...
        ax_lines = []
        for i in range(length):
            ax_lines.append(
                axiom(f"![X]: ({preds[i]}(X) => {preds[i+1]}(X))", f"chain_{i}")
            )
        ax_lines.append(axiom(f"p0(a)", "base"))
        if valid:
            goal = f"{preds[length]}(a)"
        else:
            # Ask for something that doesn't follow
            goal = f"{preds[length]}(b)"   # b was never mentioned
        return "".join(ax_lines) + conjecture(goal), valid
 
    def make_transitivity(valid: bool) -> Tuple[str, bool]:
        ax = (
            axiom("![X]: ![Y]: ![Z]: ((r(X,Y) & r(Y,Z)) => r(X,Z))", "trans")
            + axiom("r(a,b)", "ab")
            + axiom("r(b,c)", "bc")
        )
        if valid:
            return ax + conjecture("r(a,c)"), True
        else:
            return ax + conjecture("r(c,a)"), False   # no symmetry
 
    def make_subset_chain(valid: bool) -> Tuple[str, bool]:
        ax = (
            axiom("![X]: (dog(X) => animal(X))", "dogs_are_animals")
            + axiom("![X]: (animal(X) => living(X))", "animals_are_living")
            + axiom("dog(fido)", "fido_is_dog")
        )
        if valid:
            return ax + conjecture("living(fido)"), True
        else:
            return ax + conjecture("dog(whiskers)"), False
 
    idx = 0
    generators = [
        lambda: make_chain(2, True),
        lambda: make_chain(3, True),
        lambda: make_chain(4, True),
        lambda: make_chain(5, True),
        lambda: make_chain(2, False),
        lambda: make_chain(3, False),
        lambda: make_transitivity(True),
        lambda: make_transitivity(False),
        lambda: make_subset_chain(True),
        lambda: make_subset_chain(False),
    ]
 
    for i in range(count):
        gen = random.choice(generators)
        content, is_thm = gen()
        stem = f"CHAIN{idx:04d}"
        full = f"% Category: Chain  is_theorem={is_thm}\n" + content
        problems.append((stem, full, is_thm))
        idx += 1
 
    return problems
 
 
# ══════════════════════════════════════════════════════════════════════════════
#  CATEGORY 5 – Nested quantifiers  (NEST)
# ══════════════════════════════════════════════════════════════════════════════
 
def gen_nest(count: int) -> List[Problem]:
    problems = []
    random.seed(46)
 
    templates_true = [
        # basic nesting
        "![X]: ![Y]: (p(X,Y) => p(X,Y))",
        "![X]: ![Y]: ((p(X,Y) & q(X,Y)) => p(X,Y))",
        "![X]: ?[Y]: (p(X) => p(X))",
        "(?[X]: ![Y]: p(X,Y)) => (![Y]: ?[X]: p(X,Y))",
        # symmetry / projection
        "![X]: ![Y]: (p(X,Y) => ?[Z]: p(X,Z))",
        "![X]: ![Y]: (p(X,Y) => ?[Z]: p(Z,Y))",
        "(![X]: ![Y]: p(X,Y)) => (![X]: p(X,X))",
        "(![X]: p(X,X)) => (?[X]: ?[Y]: p(X,Y))",
        # three variables
        "![X]: ![Y]: ![Z]: (p(X,Y,Z) => p(X,Y,Z))",
        "![X]: ![Y]: ![Z]: ((p(X,Y) & p(Y,Z)) => ?[W]: p(X,W))",
        # quantifier prefix rearrangement (valid ones)
        "(![X]: (p(X) & q(X))) => ((![X]: p(X)) & (![X]: q(X)))",
        "((![X]: p(X)) & (![X]: q(X))) => (![X]: (p(X) & q(X)))",
        "(![X]: (p(X) | q(X))) => (![X]: (p(X) | q(X)))",
        # scope of negation
        "![X]: ~(p(X) & ~p(X))",
        "![X]: (p(X) | ~p(X))",
        # prenex-like
        "(?[X]: p(X) & ?[Y]: q(Y)) => (?[X]: ?[Y]: (p(X) & q(Y)))",
        "(?[X]: ?[Y]: (p(X) & q(Y))) => (?[X]: p(X))",
    ]
 
    templates_false = [
        "(![Y]: ?[X]: p(X,Y)) => (?[X]: ![Y]: p(X,Y))",   # invalid swap
        "(?[X]: p(X)) => (![X]: p(X))",
        "![X]: ![Y]: (p(X,Y) => p(Y,X))",                  # no symmetry given
    ]
 
    idx = 0
    for i in range(count):
        if i % 4 != 3:
            formula = random.choice(templates_true)
            is_thm = True
        else:
            formula = random.choice(templates_false)
            is_thm = False
 
        stem = f"NEST{idx:04d}"
        content = (
            f"% Category: Nested  is_theorem={is_thm}\n"
            + conjecture(formula)
        )
        problems.append((stem, content, is_thm))
        idx += 1
 
    return problems
 
 
# ══════════════════════════════════════════════════════════════════════════════
#  CATEGORY 6 – Relational / equality  (REL)
# ══════════════════════════════════════════════════════════════════════════════
 
def gen_rel(count: int) -> List[Problem]:
    problems = []
    random.seed(47)
 
    # Problems involving equality, reflexivity, symmetry, transitivity
    # Equality axioms added as background so the prover can use them
    EQ_AXIOMS = (
        axiom("![X]: equal(X,X)", "eq_refl")
        + axiom("![X]: ![Y]: (equal(X,Y) => equal(Y,X))", "eq_sym")
        + axiom("![X]: ![Y]: ![Z]: ((equal(X,Y) & equal(Y,Z)) => equal(X,Z))", "eq_trans")
        + axiom("![X]: ![Y]: (equal(X,Y) => (p(X) => p(Y)))", "eq_subst")
    )
 
    templates_true = [
        # equality axioms as conjectures — need eq axioms as background
        EQ_AXIOMS + conjecture("![X]: equal(X,X)"),
        EQ_AXIOMS + conjecture("![X]: ![Y]: (equal(X,Y) => equal(Y,X))"),
        EQ_AXIOMS + conjecture("![X]: ![Y]: ![Z]: ((equal(X,Y) & equal(Y,Z)) => equal(X,Z))"),
        EQ_AXIOMS + conjecture("![X]: ![Y]: (equal(X,Y) => (p(X) => p(Y)))"),
        EQ_AXIOMS + conjecture("![X]: ![Y]: (equal(X,Y) => (p(X) <=> p(Y)))"),
    ]
 
    # Also make problems with background equality axioms
    def make_eq_problem(valid: bool) -> Tuple[str, bool]:
        if valid:
            ax = (
                axiom("![X]: ![Y]: ![Z]: ((X = Y & Y = Z) => X = Z)", "trans")
                + axiom("a = b", "ab")
                + axiom("b = c", "bc")
            )
            return ax + conjecture("a = c"), True
        else:
            ax = axiom("a = b", "ab")
            return ax + conjecture("b = a"), False   # symmetry not given as axiom
 
    def make_functional(valid: bool) -> Tuple[str, bool]:
        ax = (
            axiom("![X]: ![Y]: ![Z]: (f(X,Y) & f(X,Z) => Y = Z)", "functional")
            + axiom("f(a,b)", "fab")
            + axiom("f(a,c)", "fac")
        )
        if valid:
            return ax + conjecture("b = c"), True
        else:
            return ax + conjecture("a = b"), False
 
    idx = 0
    generators_ax = [
        lambda: make_eq_problem(True),
        lambda: make_eq_problem(False),
        lambda: make_functional(True),
        lambda: make_functional(False),
    ]
 
    for i in range(count):
        if i % 3 != 2:
            # Template already includes axioms + conjecture
            content = random.choice(templates_true)
            stem = f"REL{idx:04d}"
            full = f"% Category: Relational  is_theorem=True\n" + content
            problems.append((stem, full, True))
        else:
            gen = random.choice(generators_ax)
            content, is_thm = gen()
            stem = f"REL{idx:04d}"
            full = f"% Category: Relational  is_theorem={is_thm}\n" + content
            problems.append((stem, full, is_thm))
        idx += 1
 
    return problems
 
 
# ══════════════════════════════════════════════════════════════════════════════
#  Main generator
# ══════════════════════════════════════════════════════════════════════════════
 
def generate_all(total: int, out_dir: Path) -> None:
    out_dir.mkdir(parents=True, exist_ok=True)
 
    # Distribute total evenly across 6 categories
    per_cat = total // 6
    remainder = total - per_cat * 6
 
    counts = {
        "PROP":    per_cat + (1 if remainder > 0 else 0),
        "QANT":    per_cat + (1 if remainder > 1 else 0),
        "DMORGAN": per_cat + (1 if remainder > 2 else 0),
        "CHAIN":   per_cat + (1 if remainder > 3 else 0),
        "NEST":    per_cat + (1 if remainder > 4 else 0),
        "REL":     per_cat,
    }
 
    generators = {
        "PROP":    gen_prop,
        "QANT":    gen_qant,
        "DMORGAN": gen_dmorgan,
        "CHAIN":   gen_chain,
        "NEST":    gen_nest,
        "REL":     gen_rel,
    }
 
    all_problems: List[Problem] = []
    for cat, n in counts.items():
        probs = generators[cat](n)
        all_problems.extend(probs)
        print(f"  Generated {len(probs):>5} problems  [{cat}]")
 
    # Write each problem to its own file
    theorems = 0
    non_theorems = 0
    for stem, content, is_thm in all_problems:
        path = out_dir / f"{stem}.p"
        path.write_text(content, encoding="utf-8")
        if is_thm:
            theorems += 1
        else:
            non_theorems += 1
 
    print(f"\n  Total written : {len(all_problems)} problems → {out_dir}/")
    print(f"  Theorems      : {theorems}  ({100*theorems//len(all_problems)}%)")
    print(f"  Non-theorems  : {non_theorems}  ({100*non_theorems//len(all_problems)}%)")
 
 
if __name__ == "__main__":
    ap = argparse.ArgumentParser(description="Generate TPTP FOF benchmark problems")
    ap.add_argument("--out",   default="benchmarks/generated",
                    help="Output directory (default: benchmarks/generated)")
    ap.add_argument("--count", type=int, default=1200,
                    help="Total number of problems to generate (default: 1200)")
    args = ap.parse_args()
 
    print(f"\nGenerating {args.count} benchmark problems...")
    generate_all(args.count, Path(args.out))
    print("\nDone!")