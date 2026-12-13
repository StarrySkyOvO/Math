"""Rebuild the Lean modules in isolation, audit printed axioms and check the tables."""
import argparse
import hashlib
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent
LEAN_DIR = ROOT / "lean"
MODULES = ("TreeBounds", "Digits", "Expansion", "BranchCost",
           "Assembly", "Bridge", "Greedy", "LogBounds")
STANDARD = {"propext", "Classical.choice", "Quot.sound"}


def run(args, env, cwd=ROOT):
    result = subprocess.run(args, cwd=cwd, env=env, stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT, text=True, encoding="utf-8")
    print(result.stdout.rstrip(), flush=True)
    if result.returncode:
        raise SystemExit(result.returncode)
    return result.stdout


def main():
    sys.stdout.reconfigure(encoding="utf-8")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", default="lean", help="Lean 4.19.0 executable")
    args = parser.parse_args()
    lean = shutil.which(args.lean)
    if lean is None:
        raise SystemExit("Cannot find Lean. Install Lean 4.19.0 or supply --lean PATH.")
    # Preserve the name of an elan shim even if it is a symbolic link.
    lean = os.path.abspath(lean)
    env = os.environ.copy()
    env.pop("PYTHONOPTIMIZE", None)
    n = 0
    with tempfile.TemporaryDirectory(prefix="colour-lean-") as build:
        env["LEAN_PATH"] = build
        version = run([lean, "--version"], env, LEAN_DIR)
        pin = (LEAN_DIR / "lean-toolchain").read_text(encoding="utf-8").strip().split(":v")[-1]
        if not re.search(r"version " + re.escape(pin) + r"[, )]", version):
            raise SystemExit(f"Please select Lean {pin} to reproduce this run.")
        for name in MODULES:
            source = LEAN_DIR / (name + ".lean")
            code = source.read_text(encoding="utf-8")
            if re.search(r"\b(sorry|admit|axiom|unsafe|native_decide)\b", code):
                raise SystemExit(f"Unexpected keyword in {source.name}")
            print(f"\n{source.name}  SHA256 {hashlib.sha256(source.read_bytes()).hexdigest()}")
            log = run([lean, "-o", str(Path(build) / (name + ".olean")), source.name], env, LEAN_DIR)
            lists = re.findall(r"depends on axioms:\s*\[([^]]*)\]", log)
            count = len(lists) + log.count("does not depend on any axioms")
            if not count or count != len(re.findall(r"^#print axioms ", code, re.M)):
                raise SystemExit(f"Incomplete axiom report in {source.name}")
            for items in lists:
                extra = {s.strip() for s in items.split(",") if s.strip()} - STANDARD
                if extra:
                    raise SystemExit(f"Unexpected axioms in {source.name}: {extra}")
            n += count
    print(f"\nPASS  {len(MODULES)} Lean modules rebuilt, {n} axiom reports checked.")
    print(f"Python {sys.version.split()[0]}")
    cuts = ROOT / "check_cuts.py"
    print(f"{cuts.name}  SHA256 {hashlib.sha256(cuts.read_bytes()).hexdigest()}")
    run([sys.executable, cuts.name], env)
    print("PASS  All checks completed. See README.md for the scope of verification.")


if __name__ == "__main__":
    main()
