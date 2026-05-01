"""
improved.py
===========
An improved proof-search algorithm built on top of Algorithm 2.
 
Three concrete improvements over the baseline
----------------------------------------------
 
1. VISITED-SET LOOP DETECTION
   The baseline has no mechanism to detect when it is revisiting a sequent
   it has already tried to prove.  In the presence of ∀L / ∃R (which keep
   their formula in the sequent), this can cause the prover to loop forever
   on even simple unsatisfiable formulas.
 
   The improved prover maintains a set of "fingerprints" (frozenset pairs)
   of already-expanded sequents.  Before expanding a node, it checks the
   set: if the sequent has been seen before, it returns False immediately.
   This converts potentially infinite loops into finite failures and lets the
   prover move on to other branches.
 
2. ITERATIVE DEEPENING ON QUANTIFIER INSTANTIATION DEPTH
   The baseline uses a fixed MAX_QUANT_DEPTH for fresh-term creation.
   Setting this too low makes the prover incomplete; too high wastes time on
   formulas that need shallow instantiation.
 
   The improved prover uses *iterative deepening*: it first tries max_depth=0
   (no fresh terms at all), then max_depth=1, 2, … up to a configurable
   ceiling.  This guarantees that formulas with shallow proofs are found
   quickly and the prover never wastes time at a depth that is too deep for
   the given formula.
 
3. COMPLEXITY-ORDERED RULE SELECTION
   The baseline applies the first applicable rule it finds (scanning formulas
   left-to-right).  The improved prover sorts formulas by their *logical
   complexity* before applying Tier-2 and Tier-3 rules.  Simpler formulas
   (atoms, literals) are processed first, which tends to prune the search
   tree by closing branches earlier.
 
Public API
----------
  prove_improved(formula, axioms, timeout, max_quant_depth)
    → ProofResult
"""

from __future__ import annotations
import time
from typing import Dict, FrozenSet, List, Optional, Set, Tuple

from formula import (
    And, Atom, Bot, Const, Exists, Formula, Forall,
    Func, Implies, Not, Or, Term, Top, complexity,
    ground_terms, subst,
)

from sequent import (
    FreshGen, Sequent,
    collect_terms_sequent, has_quant_formula, remove_duplicates,
    try_branching, try_close, try_quant_with_term,
)

from baseline import ProofResult

#==========
#improvement 3 helper - complexity-sorted deterministic rule applicaiton
#==========

def _try_deterministic_sorted(seq: Sequent) -> Optional[Sequent]:
    """
    Same logic as sequent.try_deterministic but formulas are tried in order
    of increasing complexity so that simpler decompositions happen first.
    This prunes the search space by closing branches earlier.
    """
    #build sorted index lists for the ante and succ
    sorted_ante = sorted(range(len(seq.ante)), key=lambda i: complexity(seq.ante[i]))
    sorted_succ = sorted(range(len(seq.succ)), key=lambda i: complexity(seq.succ[i]))

    #----- antecedent rules (∧L, ¬L, ∃L) -----
    for i in sorted_ante:
        f = seq.ante[i]

        if isinstance(f, And):
            new_ante = seq.ante[:i] + [f.left, f.right] + seq.ante[i+1:]
            return Sequent(new_ante, list(seq.succ))
        
        if isinstance(f, Not):
            new_ante = seq.ante[:i] + seq.ante[i+1:]
            new_succ = [f.formula] + list(seq.succ)
            return Sequent(new_ante, new_succ)
        
        if isinstance(f, Exists):
            c = FreshGen.fresh_const()
            instantiated = subst(f.formula, f.var, c)
            new_ante = seq.ante[:i] + [instantiated] + seq.ante[i+1:]
            return Sequent(new_ante, list(seq.succ))
    
    #---- succedent rules (∨R, →R, ¬R, ∀R) -----
    for i in sorted_succ:
        f = seq.succ[i]

        if isinstance(f, Or):
            new_succ = seq.succ[:i] + [f.left, f.right] + seq.succ[i+1:]
            return Sequent(list(seq.ante), new_succ)
        
        if isinstance(f, Implies):
            new_ante = list(seq.ante) + [f.left]
            new_succ = seq.succ[:i] + [f.right] + seq.succ[i+1:]
            return Sequent(new_ante, new_succ)
        
        if isinstance(f, Not):
            new_ante = list(seq.ante) + [f.formula]
            new_succ = seq.succ[:i] + seq.succ[i+1:]
            return Sequent(new_ante, new_succ)
        
        if isinstance(f, Forall):
            c = FreshGen.fresh_const()
            instantiated = subst(f.formula, f.var, c)
            new_succ = seq.succ[:i] + [instantiated] + seq.succ[i+1:]
            return Sequent(list(seq.ante), new_succ)
    
    return None

def _try_branching_sorted(seq: Sequent) -> Optional[Tuple[Sequent, Sequent]]:
    
    """
    Same as sequent.try_branching but selects the formula with the *lowest*
    complexity score first, minimising the size of sub-goals.
    """
    best_i, best_f, best_side, best_score = None, None, None, float('inf')

    for i, f in enumerate(seq.succ):
        if isinstance(f, And):
            s = complexity(f)
            if s < best_score:
                best_i, best_f, best_side, best_score = i, f, 'succ', s
    
    for i, f in enumerate(seq.ante):
        if isinstance(f, (Or, Implies)):
            s = complexity(f)
            if s < best_score:
                best_i, best_f, best_side, best_score = i, f, 'ante', s
    
    if best_f is None:
        return None
    
    i, f = best_i, best_f
    if best_side == 'succ':
        # ∧R
        rest = seq.succ[:i] + seq.succ[i+1:]
        b1 = Sequent(list(seq.ante), [f.left] + rest)
        b2 = Sequent(list(seq.ante), [f.right] + rest)
    elif isinstance(f, Or):
        # ∨L
        rest = seq.ante[:i] + seq.ante[i+1:]
        b1 = Sequent([f.left] + rest, list(seq.succ))
        b2 = Sequent([f.right] + rest, list(seq.succ))
    else:        
        # →L
        rest = seq.ante[:i] + seq.ante[i+1:]
        b1 = Sequent(list(rest), [f.left] + list(seq.succ))
        b2 = Sequent([f.right] + rest, list(seq.succ))
    
    return b1, b2

#==========
#Improvement 1+3 - core recursive with visited set
#==========

def _prove_iter(
    seq: Sequent,
    used: Dict[Formula, Set[Term]],
    visited: Set[FrozenSet],
    steps: List[int],
    deadline: float,
    max_quant_depth: int,
    quant_depth: int,
) -> bool:
    """
    recursive backward proof search with visited-set and sorted rule selection
    """
    if time.time() > deadline:
        raise TimeoutError
    
    steps[0] += 1
    seq = remove_duplicates(seq)

    #----- tier 1: closing rules -----
    if try_close(seq):
        return True
    
    #----- improvement 1: visited-set check -----
    fp = seq.fingerprint()
    if fp in visited:
        return False
    visited.add(fp)

    #----- improvement 2: complexity-sorted tier-3 rules -----
    new_seq = _try_deterministic_sorted(seq)
    if new_seq is not None:
        return _prove_iter(new_seq, used, visited, steps, deadline,
                           max_quant_depth, quant_depth)
    
    #----- improvement 3: complexity-sorted tier-3 rules -----
    branches = _try_branching_sorted(seq)
    if branches is not None:
        b1, b2 = branches
        return (
            _prove_iter(b1, dict(used), set(visited), steps, deadline,
                        max_quant_depth, quant_depth)
            and
            _prove_iter(b2, dict(used), set(visited), steps, deadline,
                         max_quant_depth, quant_depth)  
        )
    
    #----- tier 4: quantifier rules -----
    if has_quant_formula(seq):
        candidate_terms = collect_terms_sequent(seq)
        for term in candidate_terms:
            result = try_quant_with_term(seq, used, term)
            if result is not None:
                new_seq, new_used = result
                if _prove_iter(new_seq, new_used, visited, steps, deadline,
                               max_quant_depth, quant_depth):
                    return True
        
        #fresh term (bounded by iterative-deepening depth)
        if quant_depth < max_quant_depth:
            fresh = FreshGen.fresh_const()
            result = try_quant_with_term(seq, used, fresh)
            if result is not None:
                new_seq, new_used = result
                if _prove_iter(new_seq, new_used, visited, steps, deadline,
                               max_quant_depth, quant_depth + 1):
                    return True
    
    return False

#==========
#improvement 2 - iterative deepening wrapper
#==========

def prove_improved(
    formula: Formula,
    axioms: Optional[List[Formula]] = None,
    timeout: float = 30.0,
    max_quant_depth: int = 8,
) -> ProofResult:
    """
    Improved proof search combining three enhancements:
      1. Visited-set loop detection
      2. Iterative deepening on quantifier depth  (0 → max_quant_depth)
      3. Complexity-ordered rule selection
 
    Parameters
    ----------
    formula        : the conjecture to prove
    axioms         : optional list of background axioms
    timeout        : total wall-clock time limit in seconds
    max_quant_depth: ceiling for iterative deepening
 
    Returns
    -------
    ProofResult (proved, time_taken, steps, timed_out)
    """
    FreshGen.reset()
    ante = list(axioms) if axioms else []
    start_seq= Sequent(ante, [formula])

    steps = [0]
    start = time.time()
    deadline = start + timeout
    timed_out = False

    #iterative deepening: try increasing quantifier depths
    for depth_limit in range(max_quant_depth + 1):
        FreshGen.reset()
        try:
            proved = _prove_iter(
                start_seq.copy(),
                {},
                set(),
                steps,
                deadline,
                depth_limit,
                0,
            )
        except TimeoutError:
            proved = False
            timed_out = True
            break
        except RecursionError:
            proved = False
            timed_out = True
            break

        if proved:
            break
    else:
        proved = False
    
    elapsed = time.time() - start
    return ProofResult(
        proved=proved,
        time_taken=elapsed,
        steps=steps[0],
        timed_out=timed_out,
    )