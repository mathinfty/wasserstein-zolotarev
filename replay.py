"""Compile a fresh module and send all its declarations through Lean.Environment.replay.

The same compiled module is then used to check the theorems of the paper as they are
restated in check/Statements.lean.
"""
import argparse
import hashlib
import os
import re
import subprocess
import sys
import tempfile
from pathlib import Path
from verify import ALLOWED, MATHLIB, ROOT, check_env


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def statements(name, folder, env, command, version, out):
    """Check the restated theorems against the module compiled into folder."""
    program = ROOT / "check" / "Statements.lean"
    program_hash = digest(program)
    print(f"Checking {program.name} ...", flush=True)
    path = os.pathsep.join(p for p in (str(folder), env.get("LEAN_PATH")) if p)
    run = subprocess.run(command + ["-t0", "-DwarningAsError=true", str(program)],
                         cwd=ROOT / "lean", env=dict(env, LEAN_PATH=path), text=True,
                         encoding="utf8", stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    result = run.stdout.strip()
    if run.returncode or re.search(r"warning:|error:|sorryAx|^panic", result, re.M):
        raise RuntimeError(result[-3000:])
    reports = re.findall(r"^'(.+?)' depends on axioms:\s*\[([^\]]*)\]", result, re.M)
    text = program.read_text(encoding="utf8")
    theorems = {"Paper." + n for n in re.findall(r"^theorem (\S+)", text, re.M)}
    if not theorems or {n for n, _ in reports} != theorems:
        raise RuntimeError("Every theorem in Statements.lean needs one #print axioms")
    for theorem, axioms in reports:
        if not {a.strip() for a in axioms.split(",")} <= ALLOWED:
            raise RuntimeError(f"Unexpected dependencies in {theorem}")
    if program_hash != digest(program):
        raise RuntimeError("Statements.lean changed during the check")
    print(f"Statements: {len(theorems)}\nPASS", flush=True)
    report = (f"{version}\nMathlib {MATHLIB}\nSource: {name}.lean\n"
              f"Source SHA256: {digest(ROOT / 'lean' / (name + '.lean'))}\n"
              f"Statements.lean SHA256: {program_hash}\n\n{result}\n\n"
              f"Statements: {len(theorems)}\nPASS\n")
    (out / "Statements.log").write_text(report, encoding="utf8", newline="\n")


def replay(name, env, command, version, jobs, out):
    source = ROOT / "lean" / (name + ".lean")
    program = ROOT / "check" / "Replay.lean"
    source_hash, program_hash = digest(source), digest(program)
    log = out / (name + ".log")
    compiled = log.read_text(encoding="utf8") if log.is_file() else ""
    if source_hash not in compiled or not compiled.rstrip().endswith("PASS"):
        raise RuntimeError(f"No passing report for {name} in {out}. Run verify.py first")
    print(f"Compiling {name} ...", flush=True)
    with tempfile.TemporaryDirectory() as tmp:
        module = Path(tmp).resolve() / (name + ".olean")
        opts = dict(cwd=source.parent, env=env, text=True, encoding="utf8",
                    stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        build = subprocess.run(command + [f"-j{jobs}", "-t0", "-o", str(module), source.name], **opts)
        if build.returncode or re.search(r"warning:|error:|sorryAx|^panic",build.stdout,re.M):
            raise RuntimeError(build.stdout[-3000:])
        print(f"Replaying {name} ...", flush=True)
        run = subprocess.run(command + ["-t0", "--run", str(program), str(module)], **opts)
        result = run.stdout.strip()
        print(result, flush=True)
        if run.returncode or not result.endswith("\nPASS"):
            raise RuntimeError(f"Kernel replay failed for {name}")
        dependencies = re.search(r"^Transitive axioms: \[([^\]]*)\]$", result, re.M)
        if not dependencies or not {s.strip() for s in dependencies[1].split(",")} <= ALLOWED:
            raise RuntimeError(f"Unexpected dependencies in {name}")
        if name == "SharpTransport":
            statements(name, module.parent, env, command, version, out)
    if source_hash != digest(source) or program_hash != digest(program):
        raise RuntimeError("Source or replay program changed during the check")
    report = (f"{version}\nMathlib {MATHLIB}\nSource: {name}.lean\n"
              f"Source SHA256: {source_hash}\nReplay.lean SHA256: {program_hash}\n"
              f"Fresh compilation at trust level 0: PASS\n{result}\n")
    (out / (name + ".replay.log")).write_text(report, encoding="utf8", newline="\n")


def main():
    names = sorted(p.stem for p in (ROOT / "lean").glob("*.lean"))
    parser = argparse.ArgumentParser()
    parser.add_argument("files", nargs="*", metavar="MODULE", help="Omit to replay every file.")
    parser.add_argument("--cache", type=Path)
    parser.add_argument("--jobs", type=int, default=2)
    parser.add_argument("--out", type=Path, default=ROOT / "audit")
    args = parser.parse_args()
    if set(args.files) - set(names):
        parser.error(f"Expected names chosen from {names}")
    env, command, version = check_env(args.cache)
    for name in args.files or names:
        replay(name, env, command, version, args.jobs, args.out)
    return 0


if __name__ == "__main__":
    sys.exit(main())
