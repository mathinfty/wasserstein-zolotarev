"""Replay a complete source file and audit Lean's own #print axioms output.

With the Lean toolchain and Mathlib installed via Lake:
    python verify.py --all
    python verify.py
Alternatively pass --cache with a prepared offline toolchain directory.
Verification never opens the network directly.
"""
import argparse
import hashlib
import os
from pathlib import Path
import re
import subprocess
import sys
import time

ROOT = Path(__file__).resolve().parent
DEFAULT_OUT = ROOT / "tmp" / "audit"
MATHLIB = "f897ebcf72cd16f89ab4577d0c826cd14afaafc7"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
FILES = {
    'transport': ('SharpTransport', {
        'SharpTransport.Bounds.Bobkov.attainment',
        'SharpTransport.Bounds.Bobkov.candidate_constant',
        'SharpTransport.Bounds.Cap.Family.margin',
        'SharpTransport.Bounds.Cap.Family.strict',
        'SharpTransport.Bounds.Cap.Family.strict_law',
        'SharpTransport.Bounds.Cap.feasible_affine',
        'SharpTransport.Bounds.Cap.feasible_both',
        'SharpTransport.Bounds.Cap.feasible_integral',
        'SharpTransport.Bounds.Cap.general_profile',
        'SharpTransport.Bounds.Cap.one_family',
        'SharpTransport.Bounds.Cap.one_profile',
        'SharpTransport.Bounds.Cap.radial_increment',
        'SharpTransport.Bounds.Cap.simultaneous',
        'SharpTransport.Bounds.Cap.two_family',
        'SharpTransport.Bounds.Cap.two_profile',
        'SharpTransport.Bounds.CapOne.weights',
        'SharpTransport.Bounds.Dual.Adapted.patch',
        'SharpTransport.Bounds.Dual.Adapted.simultaneous',
        'SharpTransport.Bounds.Dual.Box.ramp_ends',
        'SharpTransport.Bounds.Dual.Box.ramp_shape',
        'SharpTransport.Bounds.Dual.Box.ramp_test',
        'SharpTransport.Bounds.Dual.Box.ramp_vanish',
        'SharpTransport.Bounds.Dual.Box.vanishes_of_ends',
        'SharpTransport.Bounds.Dual.adapted_of_valid',
        'SharpTransport.Bounds.Dual.best_antitone',
        'SharpTransport.Bounds.Dual.best_concave',
        'SharpTransport.Bounds.Dual.best_critical',
        'SharpTransport.Bounds.Dual.best_least',
        'SharpTransport.Bounds.Dual.best_pos',
        'SharpTransport.Bounds.Dual.best_strict',
        'SharpTransport.Bounds.Dual.best_unit',
        'SharpTransport.Bounds.Dual.clipped_sum',
        'SharpTransport.Bounds.Dual.edge_lower',
        'SharpTransport.Bounds.Dual.feasible_both',
        'SharpTransport.Bounds.Dual.flat_for_aligned',
        'SharpTransport.Bounds.Dual.flatten',
        'SharpTransport.Bounds.Dual.interior_flat',
        'SharpTransport.Bounds.Dual.modified_concave',
        'SharpTransport.Bounds.Dual.normalize',
        'SharpTransport.Bounds.Dual.reduced_scale',
        'SharpTransport.Bounds.Dual.simultaneous_of_sums',
        'SharpTransport.Bounds.Dual.small_bounds',
        'SharpTransport.Bounds.Dual.small_limit',
        'SharpTransport.Bounds.Dual.sort_with_clip',
        'SharpTransport.Bounds.Dual.strict_best',
        'SharpTransport.Bounds.Dual.strict_diameter',
        'SharpTransport.Bounds.Dual.strict_valid',
        'SharpTransport.Bounds.Dual.test_compact',
        'SharpTransport.Bounds.Dual.test_convex',
        'SharpTransport.Bounds.Dual.valid_iff_flat',
        'SharpTransport.Bounds.Dual.valid_of_flat',
        'SharpTransport.Bounds.Dual.valid_of_profile',
        'SharpTransport.Bounds.Fractional.Center.cost_limit',
        'SharpTransport.Bounds.Fractional.Center.mapped_bounded',
        'SharpTransport.Bounds.Fractional.Center.motion_integrable',
        'SharpTransport.Bounds.Fractional.Center.penalty',
        'SharpTransport.Bounds.Fractional.High.kernel_sum',
        'SharpTransport.Bounds.Fractional.Patch.Piece.join',
        'SharpTransport.Bounds.Fractional.RangeBound.diagonal',
        'SharpTransport.Bounds.Fractional.RangeBound.envelope_minimum',
        'SharpTransport.Bounds.Fractional.RangeBound.lower_envelope',
        'SharpTransport.Bounds.Fractional.RangeBound.upper_envelope',
        'SharpTransport.Bounds.Fractional.RangeBound.upper_strict',
        'SharpTransport.Bounds.Fractional.Rio.high_center',
        'SharpTransport.Bounds.Fractional.Rio.high_profile',
        'SharpTransport.Bounds.Fractional.Rio.high_strong',
        'SharpTransport.Bounds.Fractional.Rio.join_bound',
        'SharpTransport.Bounds.Fractional.Rio.low_center',
        'SharpTransport.Bounds.Fractional.Rio.low_profile',
        'SharpTransport.Bounds.Fractional.Rio.low_strong',
        'SharpTransport.Bounds.Fractional.Test.taylor',
        'SharpTransport.Bounds.Fractional.alternating',
        'SharpTransport.Bounds.Fractional.at_one',
        'SharpTransport.Bounds.Fractional.bill_integrable_parts',
        'SharpTransport.Bounds.Fractional.bill_limit',
        'SharpTransport.Bounds.Fractional.bill_meas',
        'SharpTransport.Bounds.Fractional.binary_bound',
        'SharpTransport.Bounds.Fractional.boundary_envelope',
        'SharpTransport.Bounds.Fractional.bounded',
        'SharpTransport.Bounds.Fractional.center_deficit',
        'SharpTransport.Bounds.Fractional.center_growth',
        'SharpTransport.Bounds.Fractional.center_le',
        'SharpTransport.Bounds.Fractional.center_limit',
        'SharpTransport.Bounds.Fractional.centered',
        'SharpTransport.Bounds.Fractional.deficit',
        'SharpTransport.Bounds.Fractional.extra_nonneg',
        'SharpTransport.Bounds.Fractional.flat_bound',
        'SharpTransport.Bounds.Fractional.flat_right',
        'SharpTransport.Bounds.Fractional.gainSquare_integrable',
        'SharpTransport.Bounds.Fractional.gain_integral_pos',
        'SharpTransport.Bounds.Fractional.growth',
        'SharpTransport.Bounds.Fractional.high_best',
        'SharpTransport.Bounds.Fractional.high_estimate',
        'SharpTransport.Bounds.Fractional.high_sharp',
        'SharpTransport.Bounds.Fractional.high_strict',
        'SharpTransport.Bounds.Fractional.interval_deficit',
        'SharpTransport.Bounds.Fractional.lift_samples',
        'SharpTransport.Bounds.Fractional.low_best',
        'SharpTransport.Bounds.Fractional.low_estimate',
        'SharpTransport.Bounds.Fractional.low_sharp',
        'SharpTransport.Bounds.Fractional.low_strict',
        'SharpTransport.Bounds.Fractional.mapped',
        'SharpTransport.Bounds.Fractional.midpoint_test',
        'SharpTransport.Bounds.Fractional.obstruction',
        'SharpTransport.Bounds.Fractional.optimize',
        'SharpTransport.Bounds.Fractional.pair_cost_integrable',
        'SharpTransport.Bounds.Fractional.prescribed_iff',
        'SharpTransport.Bounds.Fractional.projected',
        'SharpTransport.Bounds.Fractional.quad_attain',
        'SharpTransport.Bounds.Fractional.quad_identity',
        'SharpTransport.Bounds.Fractional.quad_integrable',
        'SharpTransport.Bounds.Fractional.quad_pointwise',
        'SharpTransport.Bounds.Fractional.quad_taylor',
        'SharpTransport.Bounds.Fractional.quad_test_integrable',
        'SharpTransport.Bounds.Fractional.quadraticRate_eq',
        'SharpTransport.Bounds.Fractional.quadraticRate_nonneg',
        'SharpTransport.Bounds.Fractional.quadraticRate_pos',
        'SharpTransport.Bounds.Fractional.quadratic_deficit',
        'SharpTransport.Bounds.Fractional.quadratic_growth',
        'SharpTransport.Bounds.Fractional.rare_bound',
        'SharpTransport.Bounds.Fractional.repeated',
        'SharpTransport.Bounds.Fractional.sharp_envelopes',
        'SharpTransport.Bounds.Fractional.shifted',
        'SharpTransport.Bounds.Fractional.simultaneous',
        'SharpTransport.Bounds.Fractional.strict',
        'SharpTransport.Bounds.Fractional.tail_error',
        'SharpTransport.Bounds.Fractional.tangent',
        'SharpTransport.Bounds.Fractional.triple_le',
        'SharpTransport.Bounds.Fractional.valid',
        'SharpTransport.Bounds.Run.absolute',
        'SharpTransport.Bounds.Run.positive',
        'SharpTransport.Bounds.Strict.Exact.rigid',
        'SharpTransport.Bounds.Strict.abs_pair',
        'SharpTransport.Bounds.Strict.ae_clear',
        'SharpTransport.Bounds.Strict.bonus_local',
        'SharpTransport.Bounds.Strict.bonus_local_of_order',
        'SharpTransport.Bounds.Strict.closed_cuts',
        'SharpTransport.Bounds.Strict.endpoint_flat',
        'SharpTransport.Bounds.Strict.extra_left',
        'SharpTransport.Bounds.Strict.gap_smooth',
        'SharpTransport.Bounds.Strict.gap_top',
        'SharpTransport.Bounds.Strict.last_cut',
        'SharpTransport.Bounds.Strict.open_cut',
        'SharpTransport.Bounds.Strict.pos_pair',
        'SharpTransport.Bounds.Strict.up_interval',
        'SharpTransport.Bounds.Transition.Shift.dual',
        'SharpTransport.Bounds.Transition.Shift.translated',
        'SharpTransport.Bounds.Transition.amplitude_lower',
        'SharpTransport.Bounds.Transition.amplitude_of_variation',
        'SharpTransport.Bounds.Transition.amplitude_pos',
        'SharpTransport.Bounds.Transition.amplitude_small',
        'SharpTransport.Bounds.Transition.amplitude_strict',
        'SharpTransport.Bounds.Transition.factorial_strict',
        'SharpTransport.Bounds.Transition.family',
        'SharpTransport.Bounds.Transition.first_bound',
        'SharpTransport.Bounds.Transition.first_peak',
        'SharpTransport.Bounds.Transition.layer_bound',
        'SharpTransport.Bounds.Transition.layer_bounds',
        'SharpTransport.Bounds.Transition.left_error',
        'SharpTransport.Bounds.Transition.make_shift',
        'SharpTransport.Bounds.Transition.necessary',
        'SharpTransport.Bounds.Transition.phase_layer',
        'SharpTransport.Bounds.Transition.right_error',
        'SharpTransport.Bounds.Transition.root_eq_layer',
        'SharpTransport.Bounds.Transition.series_bound',
        'SharpTransport.Bounds.Transition.variation',
        'SharpTransport.Bounds.Window.extend',
        'SharpTransport.Bounds.Window.half_primitive',
        'SharpTransport.Bounds.Window.mix',
        'SharpTransport.Bounds.Window.primitive',
        'SharpTransport.Bounds.Window.quarter_primitive',
        'SharpTransport.Bounds.Window.witness',
        'SharpTransport.Bounds.abs_monic',
        'SharpTransport.Bounds.absolute_best',
        'SharpTransport.Bounds.absolute_law',
        'SharpTransport.Bounds.absolute_law_local',
        'SharpTransport.Bounds.absolute_law_polynomial',
        'SharpTransport.Bounds.absolute_local',
        'SharpTransport.Bounds.absolute_window',
        'SharpTransport.Bounds.aggregate',
        'SharpTransport.Bounds.area',
        'SharpTransport.Bounds.bobkov_isGreatest',
        'SharpTransport.Bounds.cap_one_best',
        'SharpTransport.Bounds.cap_two_best',
        'SharpTransport.Bounds.critical_iff',
        'SharpTransport.Bounds.critical_optimum',
        'SharpTransport.Bounds.directional_best',
        'SharpTransport.Bounds.empirical',
        'SharpTransport.Bounds.empirical_directional_best',
        'SharpTransport.Bounds.empirical_ideal_best',
        'SharpTransport.Bounds.empirical_ordered_equality',
        'SharpTransport.Bounds.exists_extremal',
        'SharpTransport.Bounds.exists_ortho',
        'SharpTransport.Bounds.extremizers',
        'SharpTransport.Bounds.inner_adjust',
        'SharpTransport.Bounds.law_area',
        'SharpTransport.Bounds.law_cont',
        'SharpTransport.Bounds.lists_of_weights',
        'SharpTransport.Bounds.maximal_difference',
        'SharpTransport.Bounds.minorant_on',
        'SharpTransport.Bounds.modified_bound',
        'SharpTransport.Bounds.near_absolute',
        'SharpTransport.Bounds.near_sharp',
        'SharpTransport.Bounds.nonneg_on',
        'SharpTransport.Bounds.optimal_cost',
        'SharpTransport.Bounds.ordered_best',
        'SharpTransport.Bounds.ordered_probability',
        'SharpTransport.Bounds.ordered_sum',
        'SharpTransport.Bounds.ordered_symmetric',
        'SharpTransport.Bounds.phase_zero',
        'SharpTransport.Bounds.pick_rule',
        'SharpTransport.Bounds.positive_law',
        'SharpTransport.Bounds.positive_law_local',
        'SharpTransport.Bounds.positive_law_polynomial',
        'SharpTransport.Bounds.positive_law_symmetric',
        'SharpTransport.Bounds.positive_local',
        'SharpTransport.Bounds.quantile_exists',
        'SharpTransport.Bounds.quantile_optimal',
        'SharpTransport.Bounds.quantile_samples',
        'SharpTransport.Bounds.realize',
        'SharpTransport.Bounds.realize_general',
        'SharpTransport.Bounds.residual_on',
        'SharpTransport.Bounds.rio',
        'SharpTransport.Bounds.rio_best',
        'SharpTransport.Bounds.scale_best',
        'SharpTransport.Bounds.scale_bound',
        'SharpTransport.Bounds.scale_diameter',
        'SharpTransport.Bounds.scale_law',
        'SharpTransport.Bounds.secondConstant',
        'SharpTransport.Bounds.sharp_cap_one',
        'SharpTransport.Bounds.sharp_cap_two',
        'SharpTransport.Bounds.sharp_critical',
        'SharpTransport.Bounds.sharp_modified',
        'SharpTransport.Bounds.sharp_ordered',
        'SharpTransport.Bounds.sharp_quarter',
        'SharpTransport.Bounds.sharp_rio',
        'SharpTransport.Bounds.sharp_scale',
        'SharpTransport.Bounds.signed_monic',
        'SharpTransport.Bounds.step_sign',
        'SharpTransport.Bounds.strict_absolute_law',
        'SharpTransport.Bounds.strict_cap_one',
        'SharpTransport.Bounds.strict_cap_two',
        'SharpTransport.Bounds.strict_critical',
        'SharpTransport.Bounds.strict_modified',
        'SharpTransport.Bounds.strict_ordered',
        'SharpTransport.Bounds.strict_positive_law',
        'SharpTransport.Bounds.strict_positive_symmetric',
        'SharpTransport.Bounds.strict_quarter',
        'SharpTransport.Bounds.strict_rio',
        'SharpTransport.Bounds.strict_scale_law',
        'SharpTransport.Bounds.test_integrable',
        'SharpTransport.Bounds.thirdConstant',
        'SharpTransport.Bounds.window_dual',
        'SharpTransport.Bounds.window_finite',
        'SharpTransport.Bounds.window_law',
        'SharpTransport.Bounds.zeta_identity',
    }),
}

def check_env(cache):
    env = os.environ.copy()
    lean_dir = ROOT / "lean"
    if cache:
        cache = cache.expanduser().resolve()
        bin_dir = cache / "lean-4.24.0-linux" / "bin"
        env["PATH"] = str(bin_dir) + os.pathsep + env["PATH"]
        paths = (cache / "leanpath").read_text().strip().split(os.pathsep)
        if any(not Path(p).is_absolute() or cache not in Path(p).resolve().parents for p in paths):
            raise RuntimeError("Dependency path contains an unexpected directory")
        env["LEAN_PATH"] = os.pathsep.join(paths)
        ml = cache / "mathlib4"
        cmd = [str(bin_dir / "lean")]
    else:
        env.pop("LEAN_PATH", None)
        ml = lean_dir / ".lake" / "packages" / "mathlib"
        cmd = ["lake", "env", "lean"]
    if not ml.is_dir():
        raise RuntimeError("Set up Mathlib first. See README.md.")
    rev = subprocess.check_output(["git", "-C", str(ml), "rev-parse", "HEAD"],
                                  text=True).strip()
    if rev != MATHLIB:
        raise RuntimeError("Unexpected Mathlib revision " + rev)
    ver = subprocess.check_output(cmd + ["--version"], cwd=lean_dir, env=env,
                                  text=True).strip()
    if "version 4.24.0," not in ver:
        raise RuntimeError("Unexpected compiler " + ver)
    return env, cmd, ver


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--cache", type=Path)
    targets = ap.add_mutually_exclusive_group()
    for name in FILES:
        targets.add_argument("--" + name, action="store_const", const=name, dest="target")
    targets.add_argument("--all", action="store_true")
    ap.add_argument("--jobs", type=int, default=2)
    ap.add_argument("--out", type=Path, default=DEFAULT_OUT)
    args = ap.parse_args()
    if args.jobs < 1:
        ap.error("--jobs must be positive")
    if args.all:
        for target in FILES:
            option = ["--" + target]
            cmd = [sys.executable, str(ROOT/"verify.py"), "--jobs", str(args.jobs), "--out", str(args.out)] + option
            if args.cache:
                cmd += ["--cache", str(args.cache)]
            if subprocess.call(cmd):
                return 1
        return 0
    name, expected = FILES[args.target or next(iter(FILES))]
    src = ROOT / "lean" / (name + ".lean")
    args.out.mkdir(parents=True,exist_ok=True)
    report = args.out/(src.stem+".log")
    data = src.read_bytes()
    digest = hashlib.sha256(data).hexdigest()
    s = data.decode("utf8")
    imports = re.findall(r"^import (\S+)",s,re.M)
    if not imports or not all(m.startswith("Mathlib.") for m in imports):
        raise RuntimeError("Unexpected import")
    if re.search(r"\b(sorry|admit|native_decide|sorryAx|axiom|unsafe|implemented_by|extern)\b",s):
        raise RuntimeError("Unexpected token")
    env, command, version = check_env(args.cache)
    opts = [f"-j{args.jobs}", "-t0", "-DwarningAsError=true", src.name]
    header = (f"{version}\nMathlib {MATHLIB}\n"
              f"Command: lean {' '.join(opts)}\n"
              f"Source SHA256: {digest}\n"
              f"Source: {len(s.splitlines())} lines; {len(imports)} direct Mathlib imports\n")
    print(header,flush=True)
    start = time.monotonic()
    with report.open("w", encoding="utf8",newline="\n") as log:
        log.write(header+"\n")
        log.flush()
        result = subprocess.run(command+opts,cwd=src.parent,env=env,stdout=log,
                                stderr=subprocess.STDOUT,check=False)
    elapsed = time.monotonic()-start
    output = report.read_text(encoding="utf8")
    failures = []
    if result.returncode:
        failures.append(f"Compiler exit code {result.returncode}")
    if src.read_bytes() != data:
        failures.append("Source changed during compilation")
    if re.search(r"error:|warning:|sorryAx|Lean\.ofReduceBool|^panic",output,re.M):
        failures.append("Unexpected compiler diagnostic or axiom")
    checked = {}
    for name, axioms in re.findall(r"'(.+?)' depends on axioms:\s*\[([^\]]*)\]",output):
        checked[name] = {a.strip() for a in axioms.split(",") if a.strip()}
    for name in re.findall(r"'(.+?)' does not depend on any axioms",output):
        checked[name] = set()
    for name, axioms in checked.items():
        if not axioms <= ALLOWED:
            failures.append(f"Unexpected dependency {name}: {axioms-ALLOWED}")
    if not expected <= checked.keys():
        failures.append("Missing reports: "+str(sorted(expected - checked.keys())))
    if len(re.findall(r"^#print axioms ",s,re.M)) != len(checked):
        failures.append("Check number of #print axioms outputs")
    footer = (f"\nLean exit code: {result.returncode}\nDistinct axiom reports: {len(checked)}\n"
              f"Wall time in seconds: {elapsed:.2f}\n"+
              ("\n".join(failures)+"\nFAIL\n" if failures else "PASS\n"))
    with report.open("a",encoding="utf8",newline="\n") as log:
        log.write(footer)
    print(footer)
    return int(bool(failures))

if __name__ == "__main__":
    sys.exit(main())
