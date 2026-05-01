"""
run.py
======
Command-line interface for the LK theorem prover.
 
Examples
--------
  # Prove a single TPTP file with both provers
  python run.py problem.p
 
  # Prove a raw formula string
  python run.py --formula "![X]: (p(X) => p(X))"
 
  # Use only the improved prover, 10 s timeout
  python run.py problem.p --prover improved --timeout 10
 
  # Show parsed formula before proving
  python run.py problem.p --verbose
"""

from __future__ import annotations
import argparse
import sys
from pathlib import Path

from formula import Formula
from parser import extract_problem, parse_tptp_file, parse_tptp_formula
from baseline import prove_baseline
from improved import prove_improved

def _print_result(label: str, result) -> None:
    status = "✓ PROVED" if result.proved else ("⏱ TIMEOUT" if result.timed_out else "✗ NOT PROVED")
    print(f"  [{label}] {status}  |  {result.time_taken:.4f}s  |  {result.steps} steps")

def main() -> None:
    ap = argparse.ArgumentParser(
        description="LK First-Order Logic Theorem Prover"
    )
    group = ap.add_mutually_exclusive_group(required=True)
    group.add_argument("file", nargs="?", help="TPTP problem file (.p)")
    group.add_argument("--formula", "-f", help="Formula string to prove directly")

    ap.add_argument("--prover",  choices=["baseline", "improved", "both"],
                    default="both", help="Which prover to run (default: both)")
    ap.add_argument("--timeout", type=float, default=30.0,
                    help="Time limit per prover in seconds (default: 30)")
    ap.add_argument("--max-depth", type=int, default=5,
                    help="Max quantifier instantiation depth for baseline (default: 5)")
    ap.add_argument("--verbose", "-v", action="store_true",
                    help="Print the parsed formula and sequent before proving")
    args = ap.parse_args()

    #----- load formula -----
    axioms = []
    if args.formula:
        try:
            conjecture = parse_tptp_formula(args.formula)
        except SyntaxError as e:
            sys.exit(f"Parse error: {e}")
        print(f"\nFormula: {args.formula}")
    else:
        path = Path(args.file)
        if not path.exists():
            sys.exit(f"File not found: {args.file}")
        try:
            annotations = parse_tptp_file(str(path))
            axioms, conjecture = extract_problem(annotations)
        except Exception as e:
            sys.exit(f"Error loading {args.file}: {e}")
        
        if conjecture is None:
            sys.exit(f"No conjecture found in {args.file}")
        print(f"\nFile   : {path.name}")
        if axioms:
            print(f"Axioms : {len(axioms)} formula(s)")
 
    if args.verbose:
        print(f"Goal   : {conjecture}")
        if axioms:
            for i, ax in enumerate(axioms, 1):
                print(f"  Axiom {i}: {ax}")
 
    print()

    #----- run provers -----
    if args.prover in ("baseline", "both"):
        r = prove_baseline(conjecture, axioms,
                           timeout=args.timeout,
                           max_quant_depth=args.max_depth)
        _print_result("Baseline", r)
    
    if args.prover in ("improved", "both"):
        r = prove_improved(conjecture, axioms,
                           timeout=args.timeout,
                           max_quant_depth=args.max_depth + 3)
        _print_result("Improved", r)
    
    print()

if __name__ == "__main__":
    main()