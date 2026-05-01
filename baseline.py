"""
baseline.py
===========
Implements Algorithm 2 (page 67 of the textbook) exactly as described:
 
  A naïve backward proof search strategy for first-order logic using LK.
 
  Data  : A first-order logic formula A.
  Result: A derivation tree in LK.
 
  build the bottom sequent ⊢ A;
  foreach top sequent on an open branch do
    if id, ⊤R, ⊥L is applicable        → apply and close branch
    elif ∧L, ∨R, →R, ¬L, ¬R, ∀R, ∃L    → apply
    elif ∧R, ∨L, →L is applicable       → apply and create new branch
    elif ∀L or ∃R applicable and unused term exists → apply with that term
    elif ∀L or ∃R applicable            → apply with fresh term
    else                                → stop
 
The key weakness of this algorithm (which the improved version addresses)
is that ∀L and ∃R never eliminate their quantified formula, so they can
fire infinitely.  We impose a MAX_QUANT_DEPTH limit on fresh-term creation
to ensure termination; this makes the algorithm incomplete for formulas
requiring deeply nested term instantiation, but correct for everything else.
 
Public API
----------
  prove_baseline(formula, axioms, timeout, max_quant_depth)
    → ProofResult(proved, time_taken, steps)
"""

from __future__ import annotations
import time
from dataclasses import dataclass, field
from typing import Dict, List, Optional, Set, Tuple

from formula import Const, Formula, Forall, Exists, Top, Bot, Term, ground_terms
from sequent import (
    FreshGen, Sequent,
    collect_terms_sequent, has_quant_formula, remove_duplicates,
    try_branching, try_close, try_deterministic, try_quant_with_term,
)

#==========
#result type
#==========

@dataclass
class ProofResult:
    proved:      bool
    time_taken:  float          #wall-clock seconds
    steps:       int            #number of rule applications
    timed_out:   bool = False

#==========
#internal recursive prover
#==========

def _prove(
        seq: Sequent,
        used: Dict[Formula, Set[Term]],
        steps: List[int],
        deadline: float,
        max_quant_depth: int,
        quant_depth: int,
) -> bool: 
    """
    Recursive backward proof search for a single sequent.
 
    Returns True  if the sequent (and all its sub-goals) are proved.
    Returns False if the branch cannot be closed.
    """
    #----- timeout guard -----
    if time.time() > deadline:
        raise TimeoutError
    
    steps[0] += 1

    #----- normalise (remove duplicate created by repeated ∀L/∃R) -----
    seq = remove_duplicates(seq)

    #----- tier 1: closing rules -----
    if try_close(seq):
        return True
    
    #----- tier 2: deterministic single-premise rules -----
    new_seq = try_deterministic(seq)
    if new_seq is not None:
        return _prove(new_seq, used, steps, deadline, max_quant_depth, quant_depth)
    
    #----- tier 3: branching rules -----
    branches = try_branching(seq)
    if branches is not None:
        b1, b2 = branches
        #both branches must be provable for the sequent to be proved
        return (
            _prove(b1, dict(used), steps, deadline, max_quant_depth, quant_depth)
            and
            _prove(b2, dict(used), steps, deadline, max_quant_depth, quant_depth)
        )
    
    #----- tier 4: quantifier rules -----
    if has_quant_formula(seq):
        #(a) try every existing ground term that has not been used yet
        candidate_terms = collect_terms_sequent(seq)
        for term in candidate_terms:
            result = try_quant_with_term(seq, used, term)
            if result is not None:
                new_seq, new_used = result
                if _prove(new_seq, new_used, steps, deadline, max_quant_depth, quant_depth):
                    return True
                
        #(b) create a fresh constant and try that 
        if quant_depth < max_quant_depth:
            fresh = FreshGen.fresh_const()
            result = try_quant_with_term(seq, used, fresh)
            if result is not None:
                new_seq, new_used = result
                if _prove(new_seq, new_used, steps, deadline, max_quant_depth, quant_depth +1):
                    return True
    
    #----- cannnot close this branch -----
    return False

#==========
#public entry point
#==========

def prove_baseline(
    formula: Formula,
    axioms: Optional[List[Formula]] = None,
    timeout: float = 30.0,
    max_quant_depth: int = 5,
) -> ProofResult:
    """
    Try to prove *formula* (with optional *axioms*) using Algorithm 2.
 
    Parameters
    ----------
    formula        : the conjecture to prove
    axioms         : list of axiom formulas added to the antecedent
    timeout        : wall-clock time limit in seconds
    max_quant_depth: maximum number of fresh-term creations for ∀L/∃R
                     (controls termination; the baseline uses a fixed value)
 
    Returns
    -------
    ProofResult with proved=True if a closed derivation was found.
    """
    FreshGen.reset()

    #build the inintal bottom sequent: axioms ⊢ conjecture
    ante = list(axioms) if axioms else []
    seq = Sequent(ante, [formula])

    steps = [0]
    deadline = time.time() + timeout
    start = time.time()

    try:
        proved = _prove(seq, {}, steps, deadline, max_quant_depth, 0)
        timed_out = False
    except TimeoutError:
        proved = False
        timed_out = True
    except RecursionError:
        proved = False
        timed_out = True
    
    elapsed = time.time() - start
    return ProofResult(
        proved=proved,
        time_taken=elapsed,
        steps=steps[0],
        timed_out=timed_out,
    )