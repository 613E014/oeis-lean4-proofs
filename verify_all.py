#!/usr/bin/env python3
"""
Independent from-scratch Lean 4.36.0 kernel verification script for all 197 proof modules.

Usage:
    python verify_all.py [--lean /path/to/lean] [--workers 2]

Requirements:
    - Lean 4.36.0 (`lean` on PATH or passed via `--lean`). Zero Mathlib dependencies (`Std` only).
"""

import argparse
import concurrent.futures as ft
import os
import re
import shutil
import subprocess
import sys
import time
from pathlib import Path

AXIOM_RE = re.compile(
    r"^'.+' (does not depend on any axioms|depends on axioms: "
    r"\[(propext|Classical\.choice|Quot\.sound)"
    r"(, (propext|Classical\.choice|Quot\.sound))*\])$"
)
FORBIDDEN_RE = re.compile(
    r"\b(sorry|admit|axiom|native_decide|unsafe|implemented_by|extern|partial)\b"
)


def scan_forbidden(proof_dir: Path) -> list:
    hits = []
    for f in sorted(proof_dir.glob("*.lean")):
        in_block_comment = False
        for lineno, raw in enumerate(f.read_text(encoding="utf-8").splitlines(), 1):
            s = raw.strip()
            if "/-" in s:
                in_block_comment = True
            if in_block_comment:
                if "-/" in s:
                    in_block_comment = False
                continue
            if s.startswith("--") or s.startswith("#print axioms"):
                continue
            m = FORBIDDEN_RE.search(s)
            if m:
                hits.append((f.name, lineno, m.group(0), s))
    return hits


def main() -> int:
    parser = argparse.ArgumentParser(description="Verify all Lean 4.36.0 proofs from scratch.")
    parser.add_argument("--lean", default="lean", help="Path to Lean 4.36.0 executable")
    parser.add_argument("--workers", type=int, default=2, help="Max concurrent lean processes (default: 2)")
    args = parser.parse_args()

    root = Path(__file__).resolve().parent
    proof_dir = root / "lean_proofs"
    build_dir = root / "build"

    t0 = time.time()
    ver = subprocess.run([args.lean, "--version"], capture_output=True, text=True, check=True)
    print("Lean compiler:", ver.stdout.strip())

    # 1. Static token scan
    hits = scan_forbidden(proof_dir)
    if hits:
        print("FAILED static scan for forbidden tokens:", hits[:10])
        return 1
    all_files = sorted(proof_dir.glob("*.lean"))
    print(f"Static scan passed: 0 forbidden tokens across {len(all_files)} .lean files.")

    # 2. Clean build directory
    if build_dir.exists():
        shutil.rmtree(build_dir)
    build_dir.mkdir(parents=True, exist_ok=True)

    env = os.environ.copy()
    env["LEAN_PATH"] = str(build_dir)

    errors = []
    axioms_report = []
    built = 0

    def build_one(name: str):
        src = proof_dir / f"{name}.lean"
        olean = build_dir / f"{name}.olean"
        r = subprocess.run(
            [args.lean, "-j1", "-s65536", "-o", str(olean), src.name],
            cwd=str(proof_dir),
            env=env,
            capture_output=True,
            text=True,
            encoding="utf-8",
            errors="replace",
        )
        out = (r.stdout + "\n" + r.stderr).strip()
        lines = [ln.strip() for ln in out.splitlines() if ln.strip()]
        bad = [ln for ln in lines if not AXIOM_RE.match(ln)]
        return name, r.returncode, bad, lines

    def run_stage(label: str, names: list, workers: int):
        nonlocal built
        ts = time.time()
        print(f"=== Stage {label} ({len(names)} modules, workers={workers}) ===", flush=True)
        with ft.ThreadPoolExecutor(max_workers=workers) as ex:
            for name, rc, bad, lines in ex.map(build_one, names):
                built += 1
                if rc != 0 or bad:
                    print(f"  FAIL {name}: rc={rc} unexpected={bad[:5]}", flush=True)
                    errors.append((name, rc, bad))
                elif lines:
                    axioms_report.append((name, lines))
        print(f"  Completed {label} in {time.time() - ts:.1f}s (built={built}, errors={len(errors)})", flush=True)

    w = max(1, args.workers)
    run_stage("Standalone", [
        "GoBoundaryA261491", "KimberlingPart1", "RepdigitRevA401895",
        "SuperdivisorA254748", "SternSquareA391251", "SRSTriangleA384704", "KrawtchoukA397445",
        "EulerTypeBA198631", "GaussianGfA323689", "SkylineA401614",
        "MixedPartitionsA124418", "DirichletLiouvilleA299406", "AltPartitionsA182372",
        "SwitchedCQLFControl", "PowerGridCircuitTheory", "PolyTriangleA265649",
        "KharitonovRobustControl", "RiccatiControlTheory", "PowerConverterTheory",
        "SmallGainPassivityControl", "ThreePhasePowerTheory",
        "ObserverSeparationControl", "PowerFlowPTDFTheory", "KrawtchoukOdd3FamilyA397445",
    ], workers=w)
    run_stage("Layer2", [
        "ArithDerivA400171", "SRSTriangleConj1A384704", "KrawtchoukNonzeroA397445",
        "DigProdCoreR6", "SternPowerR6", "FosterNetworkSynthesis",
    ], workers=w)
    run_stage("Layer3", [
        "SRSRowsR6", "KrawtchoukSlopeR6", "KConvR6",
        "DChunksR6", "DTightR6", "DSmoothR6", "DFiniteR6",
    ], workers=w)
    run_stage("Layer4", ["SRSTriangleNaguraA384704", "KRowsR6", "DReductionR6"], workers=w)
    run_stage("KrawtchoukMore", ["KrawtchoukMoreA397445"], workers=1)
    run_stage("KCheck44R6", ["KCheck44R6"], workers=1)
    run_stage("Krawtchouk44R6", ["Krawtchouk44R6"], workers=1)
    run_stage("Krawtchouk20R7", ["Krawtchouk20R7"], workers=1)
    run_stage("KrawtchoukFamily3", ["KrawtchoukFamily3A397445"], workers=1)
    run_stage("KrawtchoukFamily4", ["KrawtchoukFamily4A397445"], workers=1)
    run_stage("KrawtchoukOdd", ["KrawtchoukOddA397445"], workers=1)
    run_stage("KrawtchoukOddFamily", ["KrawtchoukOddFamilyA397445"], workers=1)
    run_stage("DPrefixR6", sorted(p.stem for p in proof_dir.glob("DPrefixR6_*.lean")), workers=w)
    run_stage("DRoughR6_small", sorted(p.stem for p in proof_dir.glob("DRoughR6_*.lean") if p.stem != "DRoughR6_6"), workers=w)
    run_stage("DRoughR6_6", ["DRoughR6_6"], workers=1)
    run_stage("DAssemblyR6", ["DAssemblyR6"], workers=1)
    run_stage("DigProdDivA093811", ["DigProdDivA093811"], workers=1)

    if built != len(all_files):
        print(f"FAIL: built {built} modules, expected {len(all_files)}!", flush=True)
        return 1

    print(f"\n=== SUMMARY: {built}/{len(all_files)} modules built in {time.time() - t0:.1f}s, errors={len(errors)} ===")
    for name, lines in axioms_report:
        print(f"[{name}]")
        for ln in lines:
            print(f"  {ln}")

    return 1 if errors else 0


if __name__ == "__main__":
    sys.exit(main())
