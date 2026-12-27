"""Recompile the main proof, replay it, then check and replay the paper statements."""
import argparse
import hashlib
import os
import re
import subprocess
import sys
import tempfile
from pathlib import Path

from verify import ALLOWED, DEFAULT_OUT, MATHLIB, ROOT, check_env

PAPER = ("Statements", "Empirical", "Translation")


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def require_report(log, source_hash, version):
    """A matching report is a prerequisite, never a substitute for recompilation."""
    lines = log.read_text(encoding="utf8").splitlines() if log.is_file() else []
    if (lines[:2] != [version, f"Mathlib {MATHLIB}"]
            or lines[3:4] != [f"Source SHA256: {source_hash}"]
            or "Lean exit code: 0" not in lines or lines[-1:] != ["PASS"]):
        raise RuntimeError(f"No matching passing report at {log}. Run verify.py first")


def validate_reports(program, output):
    """Check every public theorem in the statement file, including multiplicities."""
    text = program.read_text(encoding="utf8")
    expected = ["Paper." + name for name in re.findall(r"^theorem (\S+)", text, re.M)]
    reports = re.findall(r"^'(.+?)' depends on axioms:\s*\[([^\]]*)\]", output, re.M)
    names = [name for name, _ in reports]
    names.extend(re.findall(r"^'(.+?)' does not depend on any axioms", output, re.M))
    if not expected or sorted(names) != sorted(expected):
        raise RuntimeError(f"Every theorem in {program.name} needs one #print axioms")
    for theorem, axioms in reports:
        if not {a.strip() for a in axioms.split(",") if a.strip()} <= ALLOWED:
            raise RuntimeError(f"Unexpected dependencies in {theorem}")
    return len(expected)


def checked_run(args, env):
    run = subprocess.run(args, cwd=ROOT / "lean", env=env, text=True, encoding="utf8",
                         stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    result = run.stdout.strip()
    if run.returncode or re.search(r"warning:|error:|sorryAx|^panic", result, re.M):
        raise RuntimeError(result[-3000:] or f"Lean exited with code {run.returncode}")
    return result


def kernel_replay(command, env, program, modules):
    result = checked_run(command + ["-t0", "--run", str(program), *map(str, modules)], env)
    print(result, flush=True)
    dependencies = re.search(r"^Transitive axioms: \[([^\]]*)\]$", result, re.M)
    if not result.endswith("\nPASS") or not dependencies:
        raise RuntimeError("Kernel replay failed")
    if not {s.strip() for s in dependencies[1].split(",")} <= ALLOWED:
        raise RuntimeError("Unexpected transitive dependencies")
    return result


def statements(module, env, command, jobs, program, header):
    """Check the three files against fresh modules and replay all four together."""
    sources = [ROOT / "check" / f"{name}.lean" for name in PAPER]
    hashes = {src: digest(src) for src in sources}
    path = os.pathsep.join(p for p in (str(module.parent), env.get("LEAN_PATH")) if p)
    modules = [module]
    outputs = []
    total = 0
    for src in sources:
        print(f"Checking {src.name} ...", flush=True)
        obj = module.parent / (src.stem + ".olean")
        opts = [f"-j{jobs}", "-t0", "-DwarningAsError=true",
                f"--root={src.parent}", "-o", str(obj), str(src)]
        result = checked_run(command + opts, dict(env, LEAN_PATH=path))
        total += validate_reports(src, result)
        outputs.append(result)
        modules.append(obj)
    print(f"Statements: {total}\nReplaying all four modules ...", flush=True)
    replayed = kernel_replay(command, env, program, modules)
    if any(hashes[src] != digest(src) for src in sources):
        raise RuntimeError("Statement file changed during the check")
    sums = "".join(f"{src.name} SHA256: {sha}\n" for src, sha in hashes.items())
    return (header + sums + "\n" + "\n".join(outputs)
            + f"\n\nStatements: {total}\nCombined replay including the main proof:\n{replayed}\n")


def replay(name, env, command, version, jobs, out):
    source = ROOT / "lean" / (name + ".lean")
    program = ROOT / "check" / "Replay.lean"
    source_hash, program_hash = digest(source), digest(program)
    require_report(out / (name + ".log"), source_hash, version)
    header = (f"{version}\nMathlib {MATHLIB}\nSource: {name}.lean\n"
              f"Source SHA256: {source_hash}\nReplay.lean SHA256: {program_hash}\n")
    print(f"Compiling {name} ...", flush=True)
    with tempfile.TemporaryDirectory() as tmp:
        module = Path(tmp).resolve() / (name + ".olean")
        checked_run(command + [f"-j{jobs}", "-t0", "-DwarningAsError=true",
                               "-o", str(module), source.name], env)
        print(f"Replaying {name} ...", flush=True)
        result = kernel_replay(command, env, program, [module])
        if name == "SharpTransport":
            paper = statements(module, env, command, jobs, program, header)
    if source_hash != digest(source) or program_hash != digest(program):
        raise RuntimeError("Source or replay program changed during the check")
    report = header + f"Fresh compilation at trust level 0: PASS\n{result}\n"
    (out / (name + ".replay.log")).write_text(report, encoding="utf8", newline="\n")
    if name == "SharpTransport":
        (out / "Statements.log").write_text(paper, encoding="utf8", newline="\n")


def main():
    names = sorted(p.stem for p in (ROOT / "lean").glob("*.lean"))
    parser = argparse.ArgumentParser()
    parser.add_argument("files", nargs="*", metavar="MODULE", help="Omit to replay every file.")
    parser.add_argument("--cache", type=Path)
    parser.add_argument("--jobs", type=int, default=2)
    parser.add_argument("--out", type=Path, default=DEFAULT_OUT)
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error("--jobs must be positive")
    if set(args.files) - set(names):
        parser.error(f"Expected names chosen from {names}")
    env, command, version = check_env(args.cache)
    for name in args.files or names:
        replay(name, env, command, version, args.jobs, args.out)
    return 0


if __name__ == "__main__":
    sys.exit(main())
