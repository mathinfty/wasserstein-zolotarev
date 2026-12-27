import SharpTransport
import Mathlib.Probability.Moments.Variance

/-!
# The numbered theorems of the paper, in one place

`SharpTransport.lean` proves the results of the paper in pieces that use its own
auxiliary definitions. This file restates Theorems 1.1 to 1.8 with the
constants and hypotheses printed in the paper. The definitions in the first
section refer to Mathlib only, so that a reader can compare the statements with
the paper without reading the proofs. Every proof below is a short deduction from
the main file.

Two companion modules cover the additional restrictions in the paper.
* Empirical.lean proves sharpness for equal-size empirical laws in every
  interval of positive length, for both noninteger ranges of Theorem 1.1.
* Translation.lean transports all cases of Theorem 1.3 from centered laws
  to laws with an arbitrary prescribed common mean.

As in the paper, `m = k - 1`. In Theorem 1.1, `r = j + α` with `j = 1, 2`.
-/

open MeasureTheory Set

noncomputable section
namespace Paper

/-! ## Definitions -/

/-- Infimum over all couplings of `μ` and `ν` of the integral of `c |v - u|`. -/
def Transport (c : ℝ → ℝ) (μ ν : Measure ℝ) : ℝ :=
  sInf {a | ∃ π : Measure (ℝ × ℝ), IsProbabilityMeasure π ∧ π.map Prod.fst = μ ∧
    π.map Prod.snd = ν ∧ a = ∫ z, c |z.2 - z.1| ∂π}

/-- `W_k^k` for an integer order. -/
def W (k : ℕ) : Measure ℝ → Measure ℝ → ℝ := Transport (fun d => d ^ k)

/-- `W_r^r` for a real order. -/
def WReal (r : ℝ) : Measure ℝ → Measure ℝ → ℝ := Transport (fun d => d ^ r)

/-- Supremum of `|∫ f dν - ∫ f dμ|` over a class of tests. -/
def TestDist (F : (ℝ → ℝ) → Prop) (μ ν : Measure ℝ) : ℝ :=
  sSup {a | ∃ f : ℝ → ℝ, F f ∧ a = |(∫ z, f z ∂ν) - ∫ z, f z ∂μ|}

/-- The class `T_k` with `k = m + 1`. -/
def Ideal (m : ℕ) (f : ℝ → ℝ) : Prop :=
  ContDiff ℝ m f ∧ ∀ u v, |iteratedDeriv m f u - iteratedDeriv m f v| ≤ |u - v|

/-- The class `T_r` with `r = j + α`. -/
def Holder (j : ℕ) (α : ℝ) (f : ℝ → ℝ) : Prop :=
  ContDiff ℝ j f ∧ ∀ u v, |iteratedDeriv j f u - iteratedDeriv j f v| ≤ |u - v| ^ α

/-- The class `T_k(s)` with `k = m + 1`. -/
def Bounded (m : ℕ) (s : ℝ) (f : ℝ → ℝ) : Prop :=
  ContDiff ℝ m f ∧ (∀ u v, |iteratedDeriv m f u - iteratedDeriv m f v| ≤ |u - v|) ∧
    ∀ j : ℕ, 1 ≤ j → j ≤ m → ∀ t, |iteratedDeriv j f t| ≤ s ^ (m + 1 - j)

/-- The moments of orders `0, ..., m` agree. -/
def SameMoments (m : ℕ) (μ ν : Measure ℝ) : Prop :=
  ∀ j ≤ m, (∫ z, z ^ j ∂μ) = ∫ z, z ^ j ∂ν

/-- The absolute moment of real order `r` is finite. -/
def HasMoment (r : ℝ) (μ : Measure ℝ) : Prop := Integrable (fun z : ℝ => |z| ^ r) μ

/-- Lebesgue measure on the interval of ranks. -/
def rank : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1)

/-- The left-continuous quantile function. -/
def quantile (μ : Measure ℝ) (u : ℝ) : ℝ := sInf {t | u ≤ ProbabilityTheory.cdf μ t}

/-- Rio's constant `K_r` for `r = 1 + α` and for `r = 2 + α`. -/
def K : ℕ → ℝ → ℝ
  | 1, r => 2 * r
  | _, r => (r - 1) * 2 ^ (r + 1)

/-- The constant `d_r` of Theorem 1.1. -/
def d : ℕ → ℝ → ℝ
  | 1, r => 2 ^ (r - 1 - 1) / r
  | _, r => 2 ^ (r - 2 - 1) / (r * (r - 1))

/-- `A_m` in Theorem 1.4. -/
def A (m : ℕ) : ℝ := (m.choose (m / 2) : ℝ) ^ 2

/-- `B_m` in Theorem 1.4. -/
def B (m : ℕ) : ℝ := if Even m then m / (m + 2) * A m else A m

/-- `C` bounds `W_k^k` by the modified distance at scale `s` on `[L, U]`. -/
def Compares (m : ℕ) (L U s C : ℝ) : Prop :=
  ∀ μ ν : Measure ℝ, IsProbabilityMeasure μ → IsProbabilityMeasure ν →
    (∀ᵐ z ∂μ, z ∈ Icc L U) → (∀ᵐ z ∂ν, z ∈ Icc L U) →
    W (m + 1) μ ν ≤ C * TestDist (Bounded m s) μ ν

/-- The least constant `C_k(U - L, s)` with `k = m + 1`. -/
def bestC (m : ℕ) (L U s : ℝ) : ℝ := sInf {C : ℝ | 0 ≤ C ∧ Compares m L U s C}

/-- The critical ratio `ρ_k`. -/
def rho (k : ℕ) : ℝ :=
  1 / 2 * Real.tan (Real.pi / (2 * k)) * Real.sin ((k / 2 : ℕ) * Real.pi / k)

end Paper

/-! ## Agreement with the definitions of the main file -/

namespace Paper
open SharpTransport.Bounds

private lemma W_eq (k : ℕ) (μ ν : Measure ℝ) : W k μ ν = WPower k μ ν := rfl

private lemma WReal_eq (r : ℝ) (μ ν : Measure ℝ) : WReal r μ ν = Fractional.WPower r μ ν := rfl

private lemma ideal_eq (m : ℕ) (μ ν : Measure ℝ) : TestDist (Ideal m) μ ν = ZetaDist m μ ν := by
  simp only [TestDist, Ideal, ZetaDist, differences, and_assoc]

private lemma holder_eq (j : ℕ) (α : ℝ) (μ ν : Measure ℝ) :
    TestDist (Holder j α) μ ν = Fractional.ZetaDist j α μ ν := rfl

private lemma bounded_eq (m : ℕ) (s : ℝ) (μ ν : Measure ℝ) :
    TestDist (Bounded m s) μ ν = Modified m s μ ν := rfl

private lemma best_eq (m : ℕ) (L U s : ℝ) : bestC m L U s = Dual.best m L U s := rfl

private lemma rho_eq (k : ℕ) : rho k = Transition.amplitude k := by
  unfold rho Transition.amplitude Transition.angle
  rw [show Real.pi / (2 * k) = Real.pi / k / 2 by ring,
    show ((k / 2 : ℕ) : ℝ) * Real.pi / k = ((k / 2 : ℕ) : ℝ) * (Real.pi / k) by ring]
  ring

private lemma A_eq (m : ℕ) : A m = factor m 1 := by
  simp [factor, central, A, show (1 : ℝ) ≠ -1 by norm_num]

private lemma B_eq {m : ℕ} (hm : 1 ≤ m) : B m = factor m (-1) := by
  unfold B factor
  by_cases h : Even m
  · obtain ⟨q, rfl⟩ := h
    have hq : 1 ≤ q := by omega
    obtain ⟨p, rfl⟩ : ∃ p, q = p + 1 := ⟨q - 1, by omega⟩
    have hc := Nat.choose_succ_right_eq (p + 1 + (p + 1)) p
    rw [show p + 1 + (p + 1) - p = p + 2 by omega] at hc
    have hc' : ((p + 1 + (p + 1)).choose (p + 1) : ℝ) * (p + 1) =
        (p + 1 + (p + 1)).choose p * (p + 2) := by exact_mod_cast hc
    rw [if_pos ⟨p + 1, rfl⟩, if_pos ⟨⟨p + 1, rfl⟩, rfl⟩, A,
      show (p + 1 + (p + 1)) / 2 = p + 1 by omega, Nat.add_sub_cancel]
    push_cast
    rw [div_mul_eq_mul_div, div_eq_iff (by positivity)]
    linear_combination 2 * ((p + 1 + (p + 1)).choose (p + 1) : ℝ) * hc'
  · rw [if_neg h, if_neg (fun h' => h h'.1), A, central]

/-! ## Integer orders -/

/-- Zhang and Zhao, Theorem 1, for every integer order `k = m + 1 ≥ 2`. -/
theorem integer_order {m : ℕ} (hm : 1 ≤ m) :
    IsLeast {C : ℝ | 0 ≤ C ∧ ∀ μ ν : Measure ℝ, IsProbabilityMeasure μ → IsProbabilityMeasure ν →
      Integrable (fun z : ℝ => |z| ^ (m + 1)) μ → Integrable (fun z : ℝ => |z| ^ (m + 1)) ν →
      SameMoments m μ ν → W (m + 1) μ ν ≤ C * TestDist (Ideal m) μ ν} (4 ^ m * m.factorial) := by
  simpa only [ideal_eq] using sharp_rio hm

/-! ## Theorem 1.1 -/

private lemma K_low (α : ℝ) : K 1 (1 + α) = Fractional.low α := by
  change 2 * (1 + α) = 2 * (α + 1)
  ring

private lemma K_high (α : ℝ) : K 2 (2 + α) = Fractional.high α := by
  change (2 + α - 1) * 2 ^ (2 + α + 1) = (α + 1) * 2 ^ (α + 3)
  rw [show 2 + α - 1 = α + 1 by ring, show 2 + α + 1 = α + 3 by ring]

private lemma d_low (α : ℝ) : d 1 (1 + α) = Fractional.lowD α := by
  change 2 ^ (1 + α - 1 - 1) / (1 + α) = 2 ^ (α - 1) / (α + 1)
  rw [show 1 + α - 1 - 1 = α - 1 by ring, show 1 + α = α + 1 by ring]

private lemma d_high (α : ℝ) : d 2 (2 + α) = Fractional.highD α := by
  change 2 ^ (2 + α - 2 - 1) / ((2 + α) * (2 + α - 1)) = 2 ^ (α - 1) / ((α + 2) * (α + 1))
  rw [show 2 + α - 2 - 1 = α - 1 by ring, show 2 + α - 1 = α + 1 by ring,
    show 2 + α = α + 2 by ring]

/-- Theorem 1.1, the best constant among all laws. -/
theorem theorem_1_1_constant {j : ℕ} (hj : j = 1 ∨ j = 2) {α : ℝ} (ha : 0 < α) (hb : α ≤ 1) :
    IsLeast {C : ℝ | 0 ≤ C ∧ ∀ μ ν : Measure ℝ, IsProbabilityMeasure μ → IsProbabilityMeasure ν →
      HasMoment (j + α) μ → HasMoment (j + α) ν → SameMoments j μ ν →
      WReal (j + α) μ ν ≤ C * TestDist (Holder j α) μ ν} (K j (j + α)) := by
  rcases hj with rfl | rfl
  · rw [Nat.cast_one, K_low]
    simpa only [Fractional.Valid, Nat.cast_one] using Fractional.low_sharp ha hb
  · rw [Nat.cast_ofNat, K_high]
    simpa only [Fractional.Valid, Nat.cast_ofNat] using Fractional.high_sharp ha hb

/-- Theorem 1.1, strictness for distinct laws. -/
theorem theorem_1_1_strict {j : ℕ} (hj : j = 1 ∨ j = 2) {α : ℝ} (ha : 0 < α) (hb : α ≤ 1)
    {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : HasMoment (j + α) μ) (hν : HasMoment (j + α) ν) (h : SameMoments j μ ν) (hne : μ ≠ ν) :
    WReal (j + α) μ ν < K j (j + α) * TestDist (Holder j α) μ ν := by
  rcases hj with rfl | rfl
  · rw [Nat.cast_one] at hμ hν ⊢
    rw [K_low]
    exact Fractional.low_strict ha hb hμ hν h hne
  · rw [Nat.cast_ofNat] at hμ hν ⊢
    rw [K_high]
    exact Fractional.high_strict ha hb hμ hν h hne

/-- Theorem 1.1, the remainder (3). -/
theorem theorem_1_1_remainder {j : ℕ} (hj : j = 1 ∨ j = 2) {α : ℝ} (ha : 0 < α) (hb : α ≤ 1)
    {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : HasMoment (j + α) μ) (hν : HasMoment (j + α) ν) (h : SameMoments j μ ν)
    {θ : ℝ → ℝ} (hθ : Monotone θ) (hθ' : ∀ z, 0 ≤ θ z ∧ θ z ≤ 1) (c : ℝ) :
    let r := (j : ℝ) + α
    let x := quantile μ
    let y := quantile ν
    let A := ∫ u, |θ (y u) - θ (x u)| * |y u - x u| ^ (r - 1) ∂rank
    let M := ∫ u, |θ (x u) - c| ^ r + |θ (y u) - c| ^ r ∂rank
    let R := K j r * d j r * M
    0 < R → WReal r μ ν + (r - 1) * A * (A / R) ^ (r - 1)⁻¹ ≤ K j r * TestDist (Holder j α) μ ν := by
  intro r x y A M R hR
  let w : Fractional.Tilt := ⟨θ, hθ, hθ'⟩
  rcases hj with rfl | rfl
  · have hK : K 1 r = Fractional.low α := by unfold r; rw [Nat.cast_one, K_low]
    have hd : d 1 r = Fractional.lowD α := by unfold r; rw [Nat.cast_one, d_low]
    unfold R at hR ⊢
    rw [hK, hd] at hR ⊢
    exact Fractional.center_deficit w c le_rfl ha hb (by unfold Fractional.low; positivity)
      (by unfold Fractional.lowD; positivity) (Fractional.Rio.low_center ha hb) hμ hν h hR
  · have hK : K 2 r = Fractional.high α := by unfold r; rw [Nat.cast_ofNat, K_high]
    have hd : d 2 r = Fractional.highD α := by unfold r; rw [Nat.cast_ofNat, d_high]
    unfold R at hR ⊢
    rw [hK, hd] at hR ⊢
    exact Fractional.center_deficit w c (by decide) ha hb (by unfold Fractional.high; positivity)
      (by unfold Fractional.highD; positivity) (Fractional.Rio.high_center ha hb) hμ hν h hR

/-- Theorem 1.1, the quadratic remainder (4) with the variance in the denominator.
Division by zero is zero in Lean, which is the convention of the paper. -/
theorem theorem_1_1_quadratic
    {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : HasMoment 2 μ) (hν : HasMoment 2 ν) (h : SameMoments 1 μ ν)
    {θ : ℝ → ℝ} (hθ : Monotone θ) (hθ' : ∀ z, 0 ≤ θ z ∧ θ z ≤ 1) :
    let x := quantile μ
    let y := quantile ν
    WReal 2 μ ν + (∫ u, |θ (y u) - θ (x u)| * |y u - x u| ^ ((2 : ℝ) - 1) ∂rank) ^ 2 /
        ProbabilityTheory.variance (fun u => θ (x u) + θ (y u)) rank ≤
      4 * TestDist (Holder 1 1) μ ν := by
  intro x y
  let w : Fractional.Tilt := ⟨θ, hθ, hθ'⟩
  let S := fun u => θ (x u) + θ (y u)
  have hm : AEMeasurable S rank :=
    (hθ.measurable.comp_aemeasurable (Quantile.measurable μ)).add
      (hθ.measurable.comp_aemeasurable (Quantile.measurable ν))
  have hv : ProbabilityTheory.variance S rank =
      Fractional.quadraticRate w ((∫ u, S u ∂rank) / 2) μ ν := by
    rw [ProbabilityTheory.variance_eq_integral hm, Fractional.quadraticRate_eq]
    refine integral_congr_ae (ae_of_all _ fun u => ?_)
    change (S u - _) ^ 2 = (S u - 2 * ((∫ u, S u ∂rank) / 2)) ^ 2
    ring
  change _ + _ / ProbabilityTheory.variance S rank ≤ _
  rw [hv]
  exact Fractional.quadratic_deficit w _ hμ hν h

/-! ## Theorems 1.2 and 1.3 -/

/-- Theorem 1.2. -/
theorem theorem_1_2 {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : HasMoment 2 μ) (hν : HasMoment 2 ν) (h : SameMoments 1 μ ν) :
    IsGreatest {v | ∃ ρ σ : Measure ℝ, IsProbabilityMeasure ρ ∧ IsProbabilityMeasure σ ∧
        HasMoment 2 ρ ∧ HasMoment 2 σ ∧
        v = WReal 2 ρ σ - 2 * WReal 2 μ ρ - 2 * WReal 2 ν σ}
      (4 * TestDist (Holder 1 1) μ ν) :=
  Fractional.quad_identity hμ hν h

/-- A centered pair with variances `V, U` and squared transport cost `V + U - 2h`. -/
structure Prescribed (V U h : ℝ) (μ ν : Measure ℝ) : Prop where
  left : IsProbabilityMeasure μ
  right : IsProbabilityMeasure ν
  moment_left : HasMoment 2 μ
  moment_right : HasMoment 2 ν
  mean_left : (∫ z, z ∂μ) = 0
  mean_right : (∫ z, z ∂ν) = 0
  var_left : (∫ z, z ^ 2 ∂μ) = V
  var_right : (∫ z, z ^ 2 ∂ν) = U
  cost : WReal 2 μ ν = V + U - 2 * h

/-- The law is carried by at most `n` points. -/
def Atoms (n : ℕ) (μ : Measure ℝ) : Prop := ∃ S : Finset ℝ, S.card ≤ n ∧ ∀ᵐ z ∂μ, z ∈ S

/-- The minimum `L` in (6). -/
def lower (V U h : ℝ) : ℝ :=
  if h < min V U then (V + U - 2 * h) * V * U / (V * U - h ^ 2) - (V + U) / 2 else |V - U| / 2

/-- The supremum `B` in (6). -/
def upper (V U h : ℝ) : ℝ := 1 / 2 * Real.sqrt ((V + U) ^ 2 - 4 * h ^ 2)

private lemma upper_eq (V U h : ℝ) : upper V U h = Fractional.quadMax V U h := by
  unfold upper Fractional.quadMax; ring

private lemma prescribed_mem {V U h : ℝ} {μ ν : Measure ℝ} (p : Prescribed V U h μ ν) :
    TestDist (Holder 1 1) μ ν ∈ Fractional.prescribed V U (V + U - 2 * h) :=
  ⟨μ, ν, p.left, p.right, p.moment_left, p.moment_right, p.mean_left, p.mean_right,
    p.var_left, p.var_right, p.cost, rfl⟩

private lemma prescribed_law {V U h : ℝ} {x y : ℝ → ℝ} (hx : Law 1 x) (hy : Law 1 y)
    (ex : (∫ t, x t ∂unitMeasure) = 0) (ey : (∫ t, y t ∂unitMeasure) = 0)
    (hV : (∫ t, (x t) ^ 2 ∂unitMeasure) = V) (hU : (∫ t, (y t) ^ 2 ∂unitMeasure) = U)
    (hh : (∫ t, x t * y t ∂unitMeasure) = h) :
    Prescribed V U h (lawOf x) (lawOf y) := by
  subst hV hU hh
  exact ⟨probability_law hx, probability_law hy, Fractional.square_law hx, Fractional.square_law hy,
    (integral_law hx continuous_id').trans ex, (integral_law hy continuous_id').trans ey,
    integral_law hx (continuous_id'.pow 2), integral_law hy (continuous_id'.pow 2),
    Fractional.RangeBound.sq_dist hx hy⟩

private lemma atoms_law {n : ℕ} {x : ℝ → ℝ} (hx : Law 1 x) (S : Finset ℝ) (hS : S.card ≤ n)
    (h : ∀ t, x t ∈ S) : Atoms n (lawOf x) :=
  ⟨S, hS, (ae_map_iff (LawArea.aemeasurable hx) S.measurableSet).mpr (ae_of_all _ h)⟩

private lemma cells_atoms (p l m h : ℝ) :
    ∃ S : Finset ℝ, S.card ≤ 3 ∧ ∀ t, Fractional.Rare.cells p l m h t ∈ S := by
  refine ⟨{l, m, h}, Finset.card_le_three, fun t => ?_⟩
  unfold Fractional.Rare.cells
  split_ifs <;> simp

/-- Theorem 1.3, the two bounds. The upper one is strict. -/
theorem theorem_1_3_bounds {V U h : ℝ} (hV : 0 < V) (hU : 0 < U) (hh : 0 < h)
    (hlt : h < Real.sqrt (V * U)) {μ ν : Measure ℝ} (p : Prescribed V U h μ ν) :
    lower V U h ≤ TestDist (Holder 1 1) μ ν ∧ TestDist (Holder 1 1) μ ν < upper V U h := by
  have hs := Fractional.sharp_envelopes hV hU hh ((Real.lt_sqrt hh.le).mp hlt)
  rw [upper_eq]
  exact ⟨hs.1.2 (prescribed_mem p), hs.2.2 _ (prescribed_mem p)⟩

/-- Theorem 1.3, attainment of the minimum by laws with at most two atoms each. -/
theorem theorem_1_3_minimum {V U h : ℝ} (hV : 0 < V) (hU : 0 < U) (hh : 0 < h)
    (hlt : h < Real.sqrt (V * U)) :
    ∃ μ ν : Measure ℝ, Prescribed V U h μ ν ∧ Atoms 2 μ ∧ Atoms 2 ν ∧
      TestDist (Holder 1 1) μ ν = lower V U h := by
  let v := Real.sqrt V
  let w := Real.sqrt U
  have hv : 0 < v := Real.sqrt_pos.mpr hV
  have hw : 0 < w := Real.sqrt_pos.mpr hU
  have ev : v ^ 2 = V := Real.sq_sqrt hV.le
  have ew : w ^ 2 = U := Real.sq_sqrt hU.le
  have hvw : 0 < v * w := mul_pos hv hw
  have hlt' : h < v * w := by rwa [← Real.sqrt_mul hV.le]
  let t := h / (v * w)
  have ht : 0 < t := div_pos hh hvw
  have ht' : t ≤ 1 := (div_le_one hvw).mpr hlt'.le
  let q := Real.sqrt t
  have hq : 0 < q := Real.sqrt_pos.mpr ht
  have eq : q ^ 2 = t := Real.sq_sqrt ht.le
  have et (c : ℝ) : t * (c / q) ^ 2 = c ^ 2 := by
    rw [div_pow, eq, mul_div_cancel₀ _ ht.ne']
  have ec : t ^ 2 * (v / q) * (w / q) = h := by
    have : t ^ 2 * (v / q) * (w / q) = t ^ 2 * (v * w) / q ^ 2 := by ring
    rw [this, eq, sq, mul_assoc, mul_div_cancel_left₀ _ ht.ne']
    exact div_mul_cancel₀ _ hvw.ne'
  have ha := div_pos hv hq
  have hb := div_pos hw hq
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := Fractional.Binary.moments ht ht' (v / q) (w / q)
  rw [et, ev] at h₃
  rw [et, ew] at h₄
  rw [ec] at h₅
  have lx := Fractional.Binary.law_x ha ht ht'
  have ly := Fractional.Binary.law_y hb ht ht'
  have p := prescribed_law lx ly h₁ h₂ h₃ h₄ h₅
  refine ⟨_, _, p, ?_, ?_, le_antisymm ?_ (theorem_1_3_bounds hV hU hh hlt p).1⟩
  · refine atoms_law lx {-(t * (v / q)), v / q} Finset.card_le_two fun u => ?_
    unfold Fractional.Binary.x
    split_ifs <;> simp
  · refine atoms_law ly {-(w / q), t * (w / q)} Finset.card_le_two fun u => ?_
    unfold Fractional.Binary.y
    split_ifs <;> simp
  · refine csSup_le ⟨_, _, Fractional.zero_test 1 1, rfl⟩ ?_
    rintro _ ⟨f, hf, rfl⟩
    have hf' : Fractional.Test 1 1 f := hf
    rw [Fractional.Binary.evaluate ha hb ht ht' hf'.1.continuous, lower]
    have hc := Fractional.Binary.cross hf' ha hb ht ht'
    have hn := Fractional.Binary.nested hf' ha hb ht ht'
    rw [et, et, ec, ev, ew] at hc hn
    split_ifs with hs
    · exact hc hs
    · exact hn hs

/-- Theorem 1.3, approach to the supremum by laws with at most three atoms each. -/
theorem theorem_1_3_supremum {V U h : ℝ} (hV : 0 < V) (hU : 0 < U) (hh : 0 < h)
    (hlt : h < Real.sqrt (V * U)) {b : ℝ} (hb : b < upper V U h) :
    ∃ μ ν : Measure ℝ, Prescribed V U h μ ν ∧ Atoms 3 μ ∧ Atoms 3 ν ∧
      b < TestDist (Holder 1 1) μ ν := by
  rw [upper_eq] at hb
  obtain ⟨p, q, p', q', hp, hq, hp', hq', hx, hy, hxy, he⟩ :=
    Fractional.Rare.vectors hV hU hh ((Real.lt_sqrt hh.le).mp hlt)
  let g (r : ℝ) := Fractional.Rare.value p' q' r - Fractional.Rare.value p q r
  have hg : Continuous g := by unfold g Fractional.Rare.value Fractional.Rare.mass; fun_prop
  have h1 : g 1 = Fractional.quadMax V U h := by
    rw [← he]
    unfold g Fractional.Rare.value Fractional.Rare.mass
    ring
  have hlim : ∀ᶠ r in nhdsWithin (1 : ℝ) (Iio 1), b < g r :=
    (hg.continuousWithinAt (x := 1) (s := Iio 1)).eventually (lt_mem_nhds (by rwa [h1]))
  obtain ⟨r, hr₀, hx', hy', hr⟩ := (hlim.and ((Fractional.Rare.ordered hp hq).and
    ((Fractional.Rare.ordered hp' hq').and
      (Ioo_mem_nhdsLT (show (0 : ℝ) < 1 from zero_lt_one))))).exists
  have ex := Fractional.Rare.sample_center p q hr
  have ey := Fractional.Rare.sample_center p' q' hr
  refine ⟨_, _, prescribed_law hx'.1 hy'.1 ex ey ((Fractional.Rare.sample_square p q hr).trans hx)
    ((Fractional.Rare.sample_square p' q' hr).trans hy)
    ((Fractional.Rare.sample_dot p q p' q' hr).trans hxy), ?_, ?_, ?_⟩
  · obtain ⟨S, hS, h⟩ := cells_atoms _ _ _ _
    exact atoms_law hx'.1 S hS h
  · obtain ⟨S, hS, h⟩ := cells_atoms _ _ _ _
    exact atoms_law hy'.1 S hS h
  · have hle := Fractional.Rare.signed_le hx'.1 hy'.1 ex ey
    rw [hx'.2, hy'.2] at hle
    exact hr₀.trans_le hle

/-- Theorem 1.3, the case `h = √(VU)`, including vanishing variances. -/
theorem theorem_1_3_boundary {V U : ℝ} (hV : 0 ≤ V) (hU : 0 ≤ U) :
    (∃ μ ν : Measure ℝ, Prescribed V U (Real.sqrt (V * U)) μ ν) ∧
    ∀ μ ν : Measure ℝ, Prescribed V U (Real.sqrt (V * U)) μ ν →
      TestDist (Holder 1 1) μ ν = |V - U| / 2 := by
  have he := Fractional.boundary_envelope hV hU (Real.sqrt_nonneg (V * U))
    (Real.sq_sqrt (mul_nonneg hV hU))
  constructor
  · obtain ⟨μ, ν, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, _⟩ :=
      he.symm.subset (mem_singleton (|V - U| / 2))
    exact ⟨μ, ν, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉⟩
  · intro μ ν p
    exact he.subset (prescribed_mem p)

/-! ## Theorem 1.4 -/

/-- The `k`-convex order with `k = m + 1`, in terms of truncated moments. -/
def ConvexOrder (m : ℕ) (μ ν : Measure ℝ) : Prop :=
  SameMoments m μ ν ∧ ∀ t : ℝ, (∫ z, (max (z - t) 0) ^ m ∂μ) ≤ ∫ z, (max (z - t) 0) ^ m ∂ν

private lemma quantile_law {m : ℕ} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : Integrable (fun z : ℝ => |z| ^ (m + 1)) μ) :
    Law m (quantile μ) ∧ lawOf (quantile μ) = μ := by
  have hc : Continuous (fun z : ℝ => |z| ^ (m + 1)) := continuous_id.abs.pow _
  refine ⟨⟨Quantile.monotone μ, (integrable_map_measure hc.aestronglyMeasurable
    (Quantile.measurable μ)).mp ?_⟩, Quantile.map_inverse μ⟩
  rw [Quantile.map_inverse μ]
  exact hμ

private lemma order_data {m : ℕ} {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hμ : Integrable (fun z : ℝ => |z| ^ (m + 1)) μ)
    (hν : Integrable (fun z : ℝ => |z| ^ (m + 1)) ν) (h : ConvexOrder m μ ν) :
    EqualMoments m (quantile μ) (quantile ν) ∧ (∀ t, 0 ≤ lawGap m (quantile μ) (quantile ν) t) ∧
      powerSum (quantile ν) (m + 1) - powerSum (quantile μ) (m + 1) =
        (∫ z, z ^ (m + 1) ∂ν) - ∫ z, z ^ (m + 1) ∂μ := by
  obtain ⟨lx, ex⟩ := quantile_law hμ
  obtain ⟨ly, ey⟩ := quantile_law hν
  have hc : ConvexComparison m (lawOf (quantile μ)) (lawOf (quantile ν)) := by
    rw [ex, ey]
    exact h
  obtain ⟨h₁, h₂⟩ := (comparison_iff lx ly).mp hc
  refine ⟨h₁, h₂, ?_⟩
  have e₁ := integral_law lx (continuous_id'.pow (m + 1))
  have e₂ := integral_law ly (continuous_id'.pow (m + 1))
  rw [ex] at e₁
  rw [ey] at e₂
  rw [e₁, e₂, powerSum, powerSum]

private lemma direction_cost {m : ℕ} (hm : 1 ≤ m) (x y : ℝ) :
    (max (y - x) 0) ^ (m + 1) / A m + (max (x - y) 0) ^ (m + 1) / B m = cost m x y := by
  rw [cost_parts, A_eq, B_eq hm]

/-- Theorem 1.4, inequality (7). -/
theorem theorem_1_4 {m : ℕ} (hm : 1 ≤ m) {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : Integrable (fun z : ℝ => |z| ^ (m + 1)) μ)
    (hν : Integrable (fun z : ℝ => |z| ^ (m + 1)) ν) (h : ConvexOrder m μ ν) :
    (∫ u, (max (quantile ν u - quantile μ u) 0) ^ (m + 1) / A m +
        (max (quantile μ u - quantile ν u) 0) ^ (m + 1) / B m ∂rank) ≤
      (∫ z, z ^ (m + 1) ∂ν) - ∫ z, z ^ (m + 1) ∂μ := by
  obtain ⟨h₁, h₂, h₃⟩ := order_data hμ hν h
  simp only [direction_cost hm]
  exact (positive_law hm (quantile_law hμ).1 (quantile_law hν).1 h₁ h₂).trans_eq h₃

/-- Theorem 1.4, strictness of (7) for `k ≥ 3`. -/
theorem theorem_1_4_strict {m : ℕ} (hm : 2 ≤ m) {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : Integrable (fun z : ℝ => |z| ^ (m + 1)) μ)
    (hν : Integrable (fun z : ℝ => |z| ^ (m + 1)) ν) (h : ConvexOrder m μ ν) (hne : μ ≠ ν) :
    (∫ u, (max (quantile ν u - quantile μ u) 0) ^ (m + 1) / A m +
        (max (quantile μ u - quantile ν u) 0) ^ (m + 1) / B m ∂rank) <
      (∫ z, z ^ (m + 1) ∂ν) - ∫ z, z ^ (m + 1) ∂μ := by
  obtain ⟨h₁, h₂, h₃⟩ := order_data hμ hν h
  obtain ⟨lx, ex⟩ := quantile_law hμ
  obtain ⟨ly, ey⟩ := quantile_law hν
  simp only [direction_cost (by omega : 1 ≤ m)]
  refine (strict_positive_law hm lx ly h₁ h₂ fun he => hne ?_).trans_eq h₃
  rw [← ex, ← ey]
  exact Measure.map_congr he

/-- Theorem 1.4, inequality (8) with its best constant and strictness. -/
theorem theorem_1_4_symmetric {m : ℕ} (hm : 1 ≤ m) :
    IsLeast {C : ℝ | 0 ≤ C ∧ ∀ μ ν : Measure ℝ, IsProbabilityMeasure μ → IsProbabilityMeasure ν →
      Integrable (fun z : ℝ => |z| ^ (m + 1)) μ → Integrable (fun z : ℝ => |z| ^ (m + 1)) ν →
      ConvexOrder m μ ν →
      W (m + 1) μ ν ≤ C * ((∫ z, z ^ (m + 1) ∂ν) - ∫ z, z ^ (m + 1) ∂μ)} (A m) ∧
    (2 ≤ m → ∀ μ ν : Measure ℝ, IsProbabilityMeasure μ → IsProbabilityMeasure ν →
      Integrable (fun z : ℝ => |z| ^ (m + 1)) μ → Integrable (fun z : ℝ => |z| ^ (m + 1)) ν →
      ConvexOrder m μ ν → μ ≠ ν →
      W (m + 1) μ ν < A m * ((∫ z, z ^ (m + 1) ∂ν) - ∫ z, z ^ (m + 1) ∂μ)) :=
  ⟨sharp_ordered hm, fun h _ _ _ _ hμ hν ho hne => strict_ordered h hμ hν ho hne⟩

/-- Theorem 1.4, both denominators are optimal on their own, already for sorted samples of
equal size in a prescribed interval. -/
theorem theorem_1_4_optimal {m : ℕ} (hm : 1 ≤ m) {L U C : ℝ} (hl : L < U) (hC : 0 ≤ C) :
    let Admissible (n : ℕ) (x y : Fin n → ℝ) : Prop :=
      0 < n ∧ Monotone x ∧ Monotone y ∧ (∀ i, x i ∈ Icc L U) ∧ (∀ i, y i ∈ Icc L U) ∧
      (∀ j ≤ m, (∑ i, x i ^ j) = ∑ i, y i ^ j) ∧
      ∀ t : ℝ, (∑ i, (max (x i - t) 0) ^ m) ≤ ∑ i, (max (y i - t) 0) ^ m
    ((∀ (n : ℕ) (x y : Fin n → ℝ), Admissible n x y →
      (∑ i, (max (y i - x i) 0) ^ (m + 1)) ≤
        C * ((∑ i, y i ^ (m + 1)) - ∑ i, x i ^ (m + 1))) → A m ≤ C) ∧
    ((∀ (n : ℕ) (x y : Fin n → ℝ), Admissible n x y →
      (∑ i, (max (x i - y i) 0) ^ (m + 1)) ≤
        C * ((∑ i, y i ^ (m + 1)) - ∑ i, x i ^ (m + 1))) → B m ≤ C) := by
  intro Admissible
  constructor
  · intro h
    rw [A_eq]
    refine empirical_directional_best hm hl (Or.inl rfl) hC fun n x y hn hx hy hmo ho hX hY => ?_
    simpa only [one_mul] using h n x y ⟨hn, hx, hy, hX, hY, hmo, ho⟩
  · intro h
    rw [B_eq hm]
    refine empirical_directional_best hm hl (Or.inr rfl) hC fun n x y hn hx hy hmo ho hX hY => ?_
    simpa only [neg_one_mul, neg_sub] using h n x y ⟨hn, hx, hy, hX, hY, hmo, ho⟩

/-! ## Theorems 1.5 to 1.8 -/

/-- The set defining `C_k(D, s)` has a least element, so the comparison holds with `bestC`. -/
theorem bestC_isLeast {m : ℕ} (hm : 1 ≤ m) {L U s : ℝ} (hl : L < U) (hs : 0 < s) :
    IsLeast {C : ℝ | 0 ≤ C ∧ Compares m L U s C} (bestC m L U s) :=
  Dual.best_least hm hl hs

/-- Theorem 1.5. -/
theorem theorem_1_5 {m : ℕ} (hm : 1 ≤ m) {L U s : ℝ} (hl : L < U) (hs : 0 < s) :
    (bestC m L U s = 4 ^ m * m.factorial ↔ rho (m + 1) * (U - L) ≤ s) ∧
    (s < rho (m + 1) * (U - L) → 4 ^ m * m.factorial < bestC m L U s) := by
  have h : bestC m L U s = 4 ^ m * m.factorial ↔ rho (m + 1) * (U - L) ≤ s := by
    rw [rho_eq, best_eq]
    exact Dual.best_critical hm hl hs
  exact ⟨h, fun hlt => lt_of_le_of_ne (Dual.best_lower hm hl hs)
    fun he => hlt.not_ge (h.mp he.symm)⟩

/-- Theorem 1.6, order two. -/
theorem theorem_1_6_two {L U s : ℝ} (hl : L < U) (hs : 0 < s) :
    let D := U - L
    let a := min s (D / 2)
    bestC 1 L U s = D ^ 2 / (a * (D - a)) :=
  (bestC_isLeast le_rfl hl hs).unique (sharp_cap_one hl hs)

/-- Theorem 1.6, order three. -/
theorem theorem_1_6_three {L U s : ℝ} (hl : L < U) (hs : 0 < s) :
    let D := U - L
    let b := min s (D / 4)
    bestC 2 L U s = D ^ 3 / (b ^ 2 * (D - 2 * b)) :=
  (bestC_isLeast (by decide) hl hs).unique (sharp_cap_two hl hs)

/-- Theorem 1.7 (i). -/
theorem theorem_1_7_strict {m : ℕ} (hm : 1 ≤ m) {L U s : ℝ} (hl : L < U) (hs : 0 < s)
    {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : ∀ᵐ z ∂μ, z ∈ Icc L U) (hν : ∀ᵐ z ∂ν, z ∈ Icc L U) (hne : μ ≠ ν) :
    W (m + 1) μ ν < bestC m L U s * TestDist (Bounded m s) μ ν :=
  Dual.strict_best hm hl hs hμ hν hne

/-- Theorem 1.7 (ii), concavity of `1 / C_k(D, s)` in the variable `s ^ m`. -/
theorem theorem_1_7_concave {m : ℕ} (hm : 1 ≤ m) {L U : ℝ} (hl : L < U) :
    ConcaveOn ℝ (Ioi 0) (fun q : ℝ => 1 / bestC m L U (q ^ (m : ℝ)⁻¹)) := by
  have hm' : m ≠ 0 := by omega
  refine ⟨convex_Ioi 0, fun p hp q hq a b ha hb hab => ?_⟩
  have hp' : 0 < p := hp
  have hq' : 0 < q := hq
  have hz : 0 < a • p + b • q := convex_Ioi (0 : ℝ) hp hq ha hb hab
  refine Dual.best_concave hm hl (Real.rpow_pos_of_pos hp' _) (Real.rpow_pos_of_pos hq' _)
    (Real.rpow_pos_of_pos hz _) ha hb hab (le_of_eq ?_)
  rw [Real.rpow_inv_natCast_pow hp'.le hm', Real.rpow_inv_natCast_pow hq'.le hm',
    Real.rpow_inv_natCast_pow hz.le hm']
  rfl

/-- Theorem 1.7 (ii), strict decrease up to the critical scale. -/
theorem theorem_1_7_decreasing {m : ℕ} (hm : 1 ≤ m) {L U : ℝ} (hl : L < U) :
    StrictAntiOn (bestC m L U) (Ioc 0 (rho (m + 1) * (U - L))) := by
  intro s hs t ht hst
  refine Dual.best_strict hm hl hs.1 hst ?_
  rw [← rho_eq]
  exact hst.trans_le ht.2

/-- Theorem 1.7 (iii). -/
theorem theorem_1_7_small {m : ℕ} (hm : 1 ≤ m) {L U : ℝ} (hl : L < U) :
    (∀ s : ℝ, 0 < s → 2 * m * s < U - L →
      (U - L) ^ (m + 1) / (s ^ m * (U - L - s)) ≤ bestC m L U s ∧
      bestC m L U s ≤ (U - L) ^ (m + 1) / (s ^ m * (U - L - 2 * m * s))) ∧
    Filter.Tendsto (fun s => bestC m L U s / ((U - L) / s) ^ m)
      (nhdsWithin 0 (Ioi 0)) (nhds 1) := by
  refine ⟨fun s hs hfit => Dual.small_bounds hm hl hs hfit, (Dual.small_limit hm hl).congr ?_⟩
  intro s
  rw [← inv_div (U - L) s, inv_pow, inv_mul_eq_div, best_eq]

/-- Theorem 1.8. -/
theorem theorem_1_8 {m : ℕ} (hm : 1 ≤ m) {D s C : ℝ} (hD : 0 < D) (hs : 0 < s) (hC : 0 < C) :
    (Compares m 0 D s C ↔ bestC m 0 D s ≤ C) ∧
    (Compares m 0 D s C ↔
      ∀ Γ : Set (ℝ × ℝ), Γ ⊆ Icc 0 D ×ˢ Icc 0 D →
        (∀ p ∈ Γ, ∀ q ∈ Γ, 0 ≤ (p.1 - q.1) * (p.2 - q.2)) →
        ∃ f, Bounded m s f ∧ (∀ t ≤ 0, f t = f 0) ∧ (∀ t ≥ D, f t = f D) ∧
          ∀ p ∈ Γ, C⁻¹ * |p.2 - p.1| ^ (m + 1) ≤ f p.2 - f p.1) := by
  constructor
  · refine ⟨fun h => (bestC_isLeast hm hD hs).2 ⟨hC.le, h⟩, fun h μ ν h₁ h₂ h₃ h₄ => ?_⟩
    refine ((bestC_isLeast hm hD hs).1.2 μ ν h₁ h₂ h₃ h₄).trans (mul_le_mul_of_nonneg_right h ?_)
    refine Real.sSup_nonneg ?_
    rintro _ ⟨f, _, rfl⟩
    exact abs_nonneg _
  · refine (Dual.valid_iff_flat hm hD hs hC).trans ⟨fun h Γ hΓ ho => ?_, fun h P ho hP => ?_⟩
    · have ho' : Dual.Aligned Γ := fun p hp q hq hlt => by
        by_contra! hc
        exact (mul_neg_of_neg_of_pos (sub_neg.mpr hlt) (sub_pos.mpr hc)).not_ge (ho p hp q hq)
      simpa only [one_div] using h Γ ho' fun p hp => hΓ hp
    · simpa only [one_div] using h P (fun p hp => hP p hp) fun p hp q hq => by
        rcases lt_trichotomy p.1 q.1 with hlt | he | hlt
        · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hlt.le)
            (sub_nonpos.mpr (ho p hp q hq hlt))
        · rw [he, sub_self, zero_mul]
        · exact mul_nonneg (sub_nonneg.mpr hlt.le) (sub_nonneg.mpr (ho q hq p hp hlt))

end Paper
end

#print axioms Paper.integer_order
#print axioms Paper.theorem_1_1_constant
#print axioms Paper.theorem_1_1_strict
#print axioms Paper.theorem_1_1_remainder
#print axioms Paper.theorem_1_1_quadratic
#print axioms Paper.theorem_1_2
#print axioms Paper.theorem_1_3_bounds
#print axioms Paper.theorem_1_3_minimum
#print axioms Paper.theorem_1_3_supremum
#print axioms Paper.theorem_1_3_boundary
#print axioms Paper.theorem_1_4
#print axioms Paper.theorem_1_4_strict
#print axioms Paper.theorem_1_4_symmetric
#print axioms Paper.theorem_1_4_optimal
#print axioms Paper.bestC_isLeast
#print axioms Paper.theorem_1_5
#print axioms Paper.theorem_1_6_two
#print axioms Paper.theorem_1_6_three
#print axioms Paper.theorem_1_7_strict
#print axioms Paper.theorem_1_7_concave
#print axioms Paper.theorem_1_7_decreasing
#print axioms Paper.theorem_1_7_small
#print axioms Paper.theorem_1_8
