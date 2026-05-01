"""
evaluate.py
===========
Batch-evaluation harness.  Loads TPTP files from a directory (or a list of
paths), runs both the baseline and improved prover on each problem, and
prints a formatted results table.
 
Usage
-----
  python evaluate.py --dir benchmarks/          # all .p / .tptp files
  python evaluate.py --files a.p b.p c.p        # specific files
  python evaluate.py --dir benchmarks/ --timeout 10 --max-depth 6
 
Output columns
--------------
  Problem      : filename stem
  B-Result     : Proved / Failed / Timeout  (Baseline)
  B-Time (s)   : wall-clock seconds
  B-Steps      : rule applications
  I-Result     : (Improved)
  I-Time (s)
  I-Steps
  Speedup      : B-Time / I-Time  (>1 = improved is faster)
"""

from __future__ import annotations
import argparse
import os
import sys
sys.setrecursionlimit(50000)
sys.stdout.reconfigure(encoding='utf-8')
import time
from pathlib import Path
from typing import List, Optional, Tuple

from parser import extract_problem, parse_tptp_file
from baseline import ProofResult, prove_baseline
from improved import prove_improved

#==========
#helpers
#==========

def _result_label(r: ProofResult) -> str:
    if r.timed_out:
        return "Timeout"
    return "Proved" if r.proved else "Failed"

def _collect_files(directory: Optional[str], files: Optional[List[str]]) -> List[Path]:
    paths: List[Path] = []
    if directory:
        d = Path(directory)
        if not d.is_dir():
            sys.exit(f"ERROR: {directory} is not a directory")
        for ext in ("*.p", "*.tptp", "*.fof"):
            paths.extend(sorted(d.glob(ext)))
    if files:
        for f in files:
            p = Path(f)
            if not p.exists():
                print(f" WARNING: {f} not found - skipping")
            else:
                paths.append(p)
    return paths

def _run_problem(
    path: Path,
    timeout: float,
    max_depth_baseline: int,
    max_depth_improved: int,
) -> Tuple[str, ProofResult, ProofResult]:
    """parse and prove one TPTP file. Returns (name, baseline_result, improved_result)"""
    try:
        annotations = parse_tptp_file(str(path))
        axioms, conjecture = extract_problem(annotations)
    except Exception as e:
        dummy = ProofResult(proved=False, time_taken=0.0, steps=0, timed_out=False)
        print(f" PARSE ERROR in {path.name}: {e}")
        return path.stem, dummy, dummy
    
    if conjecture is None:
        print(f" SKIP {path.name}: no conjecture found")
        dummy = ProofResult(proved=False, time_taken=0.0, steps=0, timed_out=False)
        return path.stem, dummy, dummy
    
    br = prove_baseline(conjecture, axioms, timeout=timeout, max_quant_depth=max_depth_baseline)
    ir = prove_improved(conjecture, axioms, timeout=timeout, max_quant_depth=max_depth_improved)
    return path.stem, br, ir

#==========
#table rendering
#==========

_HEADER = (
    f"{'Problem':<30} "
    f"{'B-Result':<10} {'B-Time':>9} {'B-Steps':>9}  "
    f"{'I-Result':<10} {'I-Time':>9} {'I-Steps':>9}  "
    f"{'Speedup':>8}"
)
_SEP = "-" * len(_HEADER)

def _row(name: str, br: ProofResult, ir: ProofResult) -> str:
    speedup = ""
    if ir.time_taken > 0 and br.time_taken > 0:
        speedup = f"{br.time_taken / ir.time_taken:.2f}"
    elif ir.time_taken == 0:
        speedup = "N/A"
    
    return (
        f"{name:<30} "
        f"{_result_label(br):<10} {br.time_taken:>9.4f} {br.steps:>9}  "
        f"{_result_label(ir):<10} {ir.time_taken:>9.4f} {ir.steps:>9}  "
        f"{speedup:>8}"
    )

def _summary(rows: List[Tuple[str, ProofResult, ProofResult]]) -> str:
    n = len(rows)
    b_proved = sum(1 for _, br, _ in rows if br.proved)
    i_proved = sum(1 for _, _, ir in rows if ir.proved)
    b_time   = sum(br.time_taken for _, br, _ in rows)
    i_time   = sum(ir.time_taken for _, _, ir in rows)
    b_to     = sum(1 for _, br, _ in rows if br.timed_out)
    i_to     = sum(1 for _, _, ir in rows if ir.timed_out)

    lines = [
        "",
        "═" * len(_HEADER),
        f"SUMMARY  ({n} problems)",
        f"  Baseline : {b_proved}/{n} proved  |  {b_to} timeouts  |  total time {b_time:.2f}s",
        f"  Improved : {i_proved}/{n} proved  |  {i_to} timeouts  |  total time {i_time:.2f}s",
    ]
    if i_time > 0:
        lines.append(f" Overall speedup: {b_time / i_time:.2f}x")
    return "\n".join(lines)

#==========
#main
#==========

def run_evaluation(
    paths: List[Path],
    timeout: float = 30.0,
    max_depth_baseline: int = 5,
    max_depth_improved: int = 8,
) -> None:
    if not paths:
        print("No problem files found.")
        return
    
    print(_HEADER)
    print(_SEP)

    rows = []
    for path in paths:
        name, br, ir = _run_problem(path, timeout, max_depth_baseline, max_depth_improved)
        rows.append((name, br, ir))
        print(_row(name, br, ir))
    
    print(_summary(rows))

def main() -> None:
    ap = argparse.ArgumentParser(description="Evaluate baseline vs improved prover on TPTP files")
    ap.add_argument("--dir",   help="Directory of TPTP problem files")
    ap.add_argument("--files", nargs="+", help="Individual TPTP file paths")
    ap.add_argument("--timeout", type=float, default=30.0, help="Per-problem time limit (seconds)")
    ap.add_argument("--max-depth", type=int, default=5,
                    help="Max quantifier depth for baseline (improved uses this + 3)")
    args = ap.parse_args()

    paths = _collect_files(args.dir, args.files)
    run_evaluation(
        paths,
        timeout=args.timeout,
        max_depth_baseline=args.max_depth,
        max_depth_improved=args.max_depth + 3,
    )

if __name__ == "__main__":
    main()