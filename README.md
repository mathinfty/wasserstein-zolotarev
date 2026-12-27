# Sharp Wasserstein–Zolotarev inequalities on the line

**Zhijun Yin**

[Paper](papers/sharp-transport.pdf) · [LaTeX](papers/sharp-transport.tex) · [References (BibTeX)](papers/references.bib) · [Real orders](lean/SharpTransport.lean#L20802) · [Quadratic bounds](lean/SharpTransport.lean#L24060) · [Verification reports](audit)

This preprint studies sharp inequalities on the real line for nonintegral orders, quantitative remainders, quadratic transport with prescribed moments, higher convex orders and test functions with bounded derivatives.

For integer orders, [Zhang and Zhao, Theorem 1](https://github.com/xarryzero/information-retention/blob/da3acb76c56e7fb546185c63726e61e9eb8cbbb3/papers/04-RioInequality/Note.pdf) established the sharp constant and the equality condition in Rio's inequality. The paper cites their result and describes how rational spacings in their construction give equal-size empirical laws. The accompanying Lean source includes a proof of the integer comparison.

## Results

- For $1<r<2$ and $2<r<3$, the constants of [Rio](https://doi.org/10.1214/08-AIHP187) are sharp. Section 7 gives quantitative remainders for all $1<r\le 3$ and finite examples. For the quadratic comparison with no prescribed variances, see also [Bołbotowski and Bouchitté](https://doi.org/10.1007/s00440-026-01527-4).
- For equal means and finite second moments, Section 8 expresses $4\zeta_2$ as an attained maximum involving three squared Wasserstein distances. A separate result gives the minimum and supremum of $\zeta_2$ for fixed variances and squared transport cost. In the nondegenerate case the minimum is attained by two-point laws, and three-point laws approach the unattained supremum while preserving all three data.
- Under the $k$-convex order, Theorem 1.4 gives optimal constants for the two directions of quantile motion. The constants differ for odd $k$.
- For [Bobkov's modified distance](https://www-users.cse.umn.edu/~bobko001/preprints/Zolotarev-type.distances.2.pdf), Theorems 1.5–1.8 identify the exact derivative scale at which the integer constant applies without matching moments. They give the best constant at every scale in orders two and three, and its small-scale equivalent at every integer order.

This manuscript is a preprint. Run `sha256sum -c SHA256SUMS` from the repository root to check the distributed files before rebuilding.

## Typesetting

The LaTeX source includes its bibliography. Run pdfLaTeX three times. The distributed PDF was built with TeX Live 2025, job name `sharp-transport` and a fixed timestamp. To reproduce it from the repository root in a POSIX shell, use the following commands.

```sh
(
    set -e
    work=$(mktemp -d)
    cp papers/sharp-transport.tex "$work/sharp-transport.tex"
    cd "$work"
    export SOURCE_DATE_EPOCH=1798286400 FORCE_SOURCE_DATE=1
    for i in 1 2 3
    do
        pdflatex -no-shell-escape -halt-on-error sharp-transport.tex
    done
    echo "$work/sharp-transport.pdf"
)
```

## Formal verification

All declarations in the next table are in `SharpTransport.Bounds` or its subnamespaces. The integer parameter `m` is one less than the order `k`. In `Fractional`, it is the number of derivatives in the definition of an order `m + α` test, with `0 < α ≤ 1`. The costs use the infimum over probability couplings. The test distances use the supremum over the indicated derivative classes. Section 14 of the paper describes the correspondence and the points where the formal and written arguments differ.

| Result | Declaration |
| --- | --- |
| Quantile formula for the integer cost | [`optimal_cost`](lean/SharpTransport.lean#L6436) |
| Area under the truncated-moment gap | [`law_area`](lean/SharpTransport.lean#L1422) |
| An optimal ideal test | [`maximal_difference`](lean/SharpTransport.lean#L6450) |
| Local absolute bound with a polynomial correction | [`absolute_law_polynomial`](lean/SharpTransport.lean#L15375) |
| Local one-sided bound with a polynomial correction | [`positive_law_polynomial`](lean/SharpTransport.lean#L15362) |
| Zhang–Zhao, Theorem 1, best integer constant | [`sharp_rio`](lean/SharpTransport.lean#L6581) |
| Zhang–Zhao, Theorem 1, strictness | [`strict_rio`](lean/SharpTransport.lean#L9897) |
| Sharpness on equal-size empirical samples | [`empirical_ideal_best`](lean/SharpTransport.lean#L15420) |
| Theorem 1.1, sharpness for $1<r<2$ | [`low_sharp`](lean/SharpTransport.lean#L20802) |
| Theorem 1.1, sharpness for $2<r<3$ | [`high_sharp`](lean/SharpTransport.lean#L20813) |
| Strictness in the lower range | [`low_strict`](lean/SharpTransport.lean#L20824) |
| Strictness in the upper range | [`high_strict`](lean/SharpTransport.lean#L20832) |
| Alternating unit moves | [`low_estimate`](lean/SharpTransport.lean#L18294) |
| Repeated four-point formula | [`high_estimate`](lean/SharpTransport.lean#L18164) |
| First-order profile bound | [`low_center`](lean/SharpTransport.lean#L22003) |
| Second-order profile bound | [`high_center`](lean/SharpTransport.lean#L22018) |
| Perturbation of quantile moves | [`mapped`](lean/SharpTransport.lean#L21473) |
| Quantitative remainder | [`center_deficit`](lean/SharpTransport.lean#L21799) |
| Quadratic remainder | [`quadratic_deficit`](lean/SharpTransport.lean#L22121) |
| Denominator after centering | [`quadraticRate_eq`](lean/SharpTransport.lean#L22068) |
| Theorem 1.2. Maximum over two auxiliary laws | [`quad_identity`](lean/SharpTransport.lean#L22634) |
| Attainment in the variational formula | [`quad_attain`](lean/SharpTransport.lean#L22571) |
| Three prescribed data in quantile form | [`prescribed_iff`](lean/SharpTransport.lean#L23949) |
| Theorem 1.3. Minimum, supremum and strictness | [`sharp_envelopes`](lean/SharpTransport.lean#L24060) |
| Theorem 1.3. Boundary case | [`boundary_envelope`](lean/SharpTransport.lean#L24070) |
| Two-point example for the minimum | [`binary_bound`](lean/SharpTransport.lean#L23419) |
| Three-point examples for the supremum | [`rare_bound`](lean/SharpTransport.lean#L23785) |
| Theorem 1.4. Higher convex order | [`sharp_ordered`](lean/SharpTransport.lean#L6589) |
| Strictness under higher convex order | [`strict_ordered`](lean/SharpTransport.lean#L9921) |
| Directional comparison | [`positive_law`](lean/SharpTransport.lean#L4144) |
| Strictness of the directional comparison | [`strict_positive_law`](lean/SharpTransport.lean#L9866) |
| Best directional constants | [`directional_best`](lean/SharpTransport.lean#L5283) |
| Directional examples on an interval | [`empirical_directional_best`](lean/SharpTransport.lean#L15530) |
| Equality example in order two | [`empirical_ordered_equality`](lean/SharpTransport.lean#L15449) |
| Theorem 1.5. Critical scale | [`critical_iff`](lean/SharpTransport.lean#L15302) |
| Optimality at and above the threshold | [`critical_optimum`](lean/SharpTransport.lean#L15309) |
| Strictness at and above the threshold | [`strict_critical`](lean/SharpTransport.lean#L14546) |
| Theorem 1.6. Every scale in order two | [`sharp_cap_one`](lean/SharpTransport.lean#L12949) |
| Strictness in order two | [`strict_cap_one`](lean/SharpTransport.lean#L12937) |
| Theorem 1.6. Every scale in order three | [`sharp_cap_two`](lean/SharpTransport.lean#L12976) |
| Strictness in order three | [`strict_cap_two`](lean/SharpTransport.lean#L12943) |
| Least constant at an arbitrary scale | [`best_least`](lean/SharpTransport.lean#L16943) |
| Reduction to the unit interval | [`best_unit`](lean/SharpTransport.lean#L17832) |
| Theorem 1.7. Strictness at every scale | [`strict_best`](lean/SharpTransport.lean#L17246) |
| Concavity of the reciprocal | [`best_concave`](lean/SharpTransport.lean#L17071) |
| Strict decrease up to the critical scale | [`best_strict`](lean/SharpTransport.lean#L17146) |
| Bounds for small scales | [`small_bounds`](lean/SharpTransport.lean#L17728) |
| Asymptotic equivalent at zero | [`small_limit`](lean/SharpTransport.lean#L17748) |
| Theorem 1.8. Dual characterization by flat tests | [`valid_iff_flat`](lean/SharpTransport.lean#L16498) |
| Optimal uniform increment for a flat test | [`bobkov_isGreatest`](lean/SharpTransport.lean#L7006) |
| Pasting tests on disjoint intervals | [`valid_of_profile`](lean/SharpTransport.lean#L17303) |

### Statements of the numbered theorems

The definitions in the `Paper` namespace use Mathlib's measures, integrals and derivatives. The following three files connect them to the main proof.

| File | Scope |
| --- | --- |
| [Statements.lean](check/Statements.lean) | The integer comparison and Theorems 1.1–1.8, including the variance denominator in (4) and the atom counts in Theorem 1.3 for centered laws. |
| [Empirical.lean](check/Empirical.lean) | `theorem_1_1_empirical` proves sharpness in both noninteger ranges. Each law is an equal-weight sum of point masses. Both samples have the same positive size and lie in a set containing a nondegenerate closed interval. |
| [Translation.lean](check/Translation.lean) | The four `theorem_1_3_*_at` results prescribe an arbitrary common mean. Translation preserves both distances and the bounds on the numbers of atoms, including the two-atom minimum and three-atom approximation. The boundary formula includes zero variances. |

### Running the checks

Use Lean 4.24.0, Lake, Git and Python 3.10 or later. Mathlib is pinned to revision `f897ebcf72cd16f89ab4577d0c826cd14afaafc7`. From this directory run

```sh
cd lean
lake exe cache get
cd ..
python -B verify.py --all --jobs 2
python -B replay.py --jobs 2
```

Use `python3` in environments where that is the Python 3 command. The first command under Lake resolves the pinned dependencies and downloads their compiled cache. The proof file has no other local dependencies. The second script needs a passing report from the first in the same output directory.

Both scripts write to `tmp/audit` by default, leaving the distributed reports in `audit` intact. To use another directory, supply the same `--out DIR` to both commands. The replay checks the source digest, Lean version, Mathlib revision and successful exit in the verification report. A matching report from a previous run in that directory is sufficient. The replay always recompiles the source.

Run `python -B -m unittest discover -s check` for fast regression tests of report handling.

### Scope of the reports

The [source check](audit/SharpTransport.log) ran Lean at trust level zero with warnings treated as errors. It checked 256 distinct axiom reports. The [replay](audit/SharpTransport.replay.log) recompiled the source in a temporary directory and replayed 2306 local declarations, including 1893 theorem declarations, against a fresh environment containing only the imports. These counts include auxiliary declarations generated by Lean.

The [statement check](audit/Statements.log) compiles the three files above against the freshly built proof and checks one axiom report for each of their 28 public theorems. A second kernel replay checks all four modules together from their Lean and Mathlib imports. Its 2452 declarations include the 2306 from the main proof.

The only transitive axioms reported were `propext`, `Classical.choice` and `Quot.sound`. The [replay program](check/Replay.lean) rejects local axioms, unsafe and partial declarations, duplicate names, unexpected imports and extra transitive axioms. It uses the same Lean kernel as the source check. Neither check establishes the novelty of the statements.

The SHA-256 digest of the theorem source is `72b70b432c43e93b2c2710cd227affef072baf1e64c6006b5682c774a15dc1e2`. Verification regenerates the log files, including timings.
