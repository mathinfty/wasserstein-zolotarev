import Statements

/-!
# Common sample size and prescribed support in Theorem 1.1

All samples are indexed by the same nonempty finite set on both sides.
A sample may contain repetitions. The ambient set need only contain a
nondegenerate closed interval.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal

noncomputable section
namespace Paper

/-- The probability law of a uniform draw from the labelled sample, for nonzero size. -/
def empirical {n : ℕ} (x : Fin n → ℝ) : Measure ℝ :=
  (n : ℝ≥0∞)⁻¹ • ∑ i, Measure.dirac (x i)

/-- The comparison on pairs of samples with matching power sums and the same size. -/
def SampleComparison (j : ℕ) (α : ℝ) (I : Set ℝ) (C : ℝ) : Prop :=
  ∀ (n : ℕ) (x y : Fin n → ℝ), 0 < n → (∀ i, x i ∈ I) → (∀ i, y i ∈ I) →
    (∀ k ≤ j, (∑ i, x i ^ k) = ∑ i, y i ^ k) →
    WReal (j + α) (empirical x) (empirical y) ≤
      C * TestDist (Holder j α) (empirical x) (empirical y)

namespace Arrays

open SharpTransport.Bounds
open SharpTransport.Bounds.Fractional
variable {n m : ℕ} {α C r L U : ℝ} {I : Set ℝ}

private lemma prob (hn : 0 < n) (x : Fin n → ℝ) : IsProbabilityMeasure (empirical x) := by
  constructor
  rw [empirical, Measure.smul_apply, Measure.finset_sum_apply]
  simp only [Measure.dirac_apply_of_mem (mem_univ _), Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (by exact_mod_cast hn.ne') (ENNReal.natCast_ne_top n)

private lemma supported (x : Fin n → ℝ) : ∀ᵐ z ∂empirical x, z ∈ range x := by
  rw [ae_iff, empirical, Measure.smul_apply, Measure.finset_sum_apply]
  have h (i : Fin n) : Measure.dirac (x i) {z | z ∉ range x} = 0 := by
    rw [Measure.dirac_apply, indicator_of_notMem (by simp)]
  simp only [h, Finset.sum_const_zero, smul_zero]

private lemma mean (hn : 0 < n) (x : Fin n → ℝ) (f : ℝ → ℝ) :
    Integrable f (empirical x) ∧ (∫ z, f z ∂empirical x) = (∑ i, f (x i)) / (n : ℝ) := by
  have hi (i : Fin n) (_ : i ∈ Finset.univ) : Integrable f (Measure.dirac (x i)) :=
    integrable_dirac (by simp)
  unfold empirical
  constructor
  · exact (integrable_finset_sum_measure.mpr hi).smul_measure
      (ENNReal.inv_ne_top.mpr (by exact_mod_cast hn.ne'))
  rw [integral_smul_measure, integral_finset_sum_measure hi]
  simp only [integral_dirac, ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul,
    div_eq_mul_inv, mul_comm]

private lemma admissible (hj : m = 1 ∨ m = 2) (ha : 0 < α) (hb : α ≤ 1) (I : Set ℝ) :
    SampleComparison m α I (K m (m + α)) := by
  intro n x y hn _ _ he
  refine (theorem_1_1_constant hj ha hb).1.2 _ _ (prob hn x) (prob hn y)
    (mean hn x _).1 (mean hn y _).1 ?_
  intro k hk
  rw [(mean hn x (fun z => z ^ k)).2, (mean hn y (fun z => z ^ k)).2, he k hk]

/-- Pull back a test function without changing its Hölder bound. -/
private lemma pull {b : ℝ} (hb : 0 < b) (a : ℝ) {f : ℝ → ℝ} (hf : Test m α f) :
    Test m α (fun z => (b ^ ((m : ℝ) + α))⁻¹ * f (a + b*z)) := by
  have h : ContDiff ℝ m (fun z => f (a + b*z)) :=
    hf.1.comp (contDiff_const.add (contDiff_const.mul contDiff_id))
  refine ⟨contDiff_const.mul h, fun u v => ?_⟩
  rw [iteratedDeriv_const_mul h.contDiffAt, iteratedDeriv_const_mul h.contDiffAt,
    Transition.jet_affine hf.1, Transition.jet_affine hf.1, ← mul_sub, ← mul_sub,
    abs_mul, abs_mul, abs_of_pos (by positivity : 0 < (b ^ ((m : ℝ) + α))⁻¹),
    abs_of_pos (pow_pos hb m)]
  have ht := hf.2 (a + b*u) (a + b*v)
  rw [add_sub_add_left_eq_sub, ← mul_sub, abs_mul, abs_of_pos hb,
    Real.mul_rpow hb.le (abs_nonneg _)] at ht
  rw [inv_mul_le_iff₀ (by positivity), Real.rpow_add hb, Real.rpow_natCast, mul_assoc]
  exact mul_le_mul_of_nonneg_left ht (pow_pos hb m).le

/-- A finite dual certificate bounds the cost of every coupling. Repeated
sample values need not have the same label or the same dual value. -/
private lemma dual (hn : 0 < n) (hr : 0 ≤ r) (x y p q : Fin n → ℝ)
    (h : ∀ i j, q j - p i ≤ |y j - x i| ^ r) :
    (∑ i, (q i - p i)) / (n : ℝ) ≤ WReal r (empirical x) (empirical y) := by
  letI : NeZero n := ⟨hn.ne'⟩
  let A (u : ℝ) := Finset.univ.sup' Finset.univ_nonempty (fun j => q j - |y j - u| ^ r)
  let B (v : ℝ) := Finset.univ.inf' Finset.univ_nonempty (fun i => A (x i) + |v - x i| ^ r)
  have hA : Continuous A := Continuous.finset_sup'_apply (f := fun j u => q j - |y j - u| ^ r)
    Finset.univ_nonempty (fun j _ => continuous_const.sub
      ((continuous_moment hr).comp (continuous_const.sub continuous_id')))
  have hB : Continuous B := Continuous.finset_inf'_apply (f := fun i v => A (x i) + |v - x i| ^ r)
    Finset.univ_nonempty (fun i _ => continuous_const.add
      ((continuous_moment hr).comp (continuous_id'.sub continuous_const)))
  have hp (i) : A (x i) ≤ p i := Finset.sup'_le _ _ (fun j _ => sub_le_comm.mp (h i j))
  have hq (j) : q j ≤ B (y j) := by
    apply Finset.le_inf'
    exact fun i _ => sub_le_iff_le_add.mp (Finset.le_sup'
      (fun l => q l - |y l - x i| ^ r) (Finset.mem_univ j))
  obtain ⟨ia, ea⟩ := mean hn x A
  obtain ⟨ib, eb⟩ := mean hn y B
  have avg : (∑ i, (q i - p i)) / (n : ℝ) ≤
      (∫ v, B v ∂empirical y) - ∫ u, A u ∂empirical x := by
    rw [eb, ea, ← sub_div, ← Finset.sum_sub_distrib]
    exact div_le_div_of_nonneg_right
      (Finset.sum_le_sum fun i _ => sub_le_sub (hq i) (hp i)) (Nat.cast_nonneg _)
  letI := prob hn x
  letI := prob hn y
  refine avg.trans (le_csInf (show (Fractional.costs r (empirical x) (empirical y)).Nonempty from
    ⟨_, Fractional.quantile_cost hr _ _⟩) ?_)
  rintro z ⟨π, _, hx, hy, rfl⟩
  have hu : AEMeasurable Prod.fst π := measurable_fst.aemeasurable
  have hv : AEMeasurable Prod.snd π := measurable_snd.aemeasurable
  have ia' : Integrable (fun z : ℝ × ℝ => A z.1) π :=
    (integrable_map_measure hA.aestronglyMeasurable hu).mp (hx.symm ▸ ia)
  have ib' : Integrable (fun z : ℝ × ℝ => B z.2) π :=
    (integrable_map_measure hB.aestronglyMeasurable hv).mp (hy.symm ▸ ib)
  have ix : Fractional.FiniteMoment r (π.map Prod.fst) := by rw [hx]; exact (mean hn x _).1
  have iy : Fractional.FiniteMoment r (π.map Prod.snd) := by rw [hy]; exact (mean hn y _).1
  have hs : ∀ᵐ u ∂π.map Prod.fst, u ∈ range x := hx.symm ▸ supported x
  rw [← hy, ← hx, integral_map hv hB.aestronglyMeasurable,
    integral_map hu hA.aestronglyMeasurable, ← integral_sub ib' ia']
  refine integral_mono_ae (ib'.sub ia') (Fractional.int_cost hr hu hv ix iy) ?_
  filter_upwards [ae_of_ae_map hu hs] with z hz
  obtain ⟨i, hi⟩ := hz
  change B z.2 - A z.1 ≤ |z.2 - z.1| ^ r
  rw [← hi, sub_le_iff_le_add']
  exact Finset.inf'_le (fun l => A (x l) + |z.2 - x l| ^ r) (Finset.mem_univ i)

private lemma obstruction (ha : 0 < α) (hc : 0 ≤ C) (hv : SampleComparison m α I C)
    (x y p q : Fin n → ℝ) (hn : 0 < n) (hx : ∀ i, x i ∈ I) (hy : ∀ i, y i ∈ I)
    (hcost : ∀ i j, q j - p i ≤ |y j - x i| ^ ((m : ℝ) + α))
    (he : SharpTransport.Moments m x y) {B : ℝ}
    (ht : ∀ f : ℝ → ℝ, Test m α f → |∑ i, (f (y i) - f (x i))| ≤ B) :
    (∑ i, (q i - p i)) ≤ C * B := by
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have bound : TestDist (Holder m α) (empirical x) (empirical y) ≤ B / (n : ℝ) := by
    apply csSup_le (show (Fractional.differences m α (empirical x) (empirical y)).Nonempty from
      ⟨_, _, Fractional.zero_test m α, rfl⟩)
    rintro z ⟨f, hf, rfl⟩
    rw [(mean hn y f).2, (mean hn x f).2, ← sub_div, ← Finset.sum_sub_distrib,
      abs_div, abs_of_pos hn']
    exact div_le_div_of_nonneg_right (ht f hf) hn'.le
  apply (div_le_div_iff_of_pos_right hn').mp
  rw [mul_div_assoc]
  exact ((dual hn (by positivity) x y p q hcost).trans (hv n x y hn hx hy he)).trans
    (mul_le_mul_of_nonneg_left bound hc)

/-- Reindex a finite witness and fit it into the specified interval. The
dual certificate and the test bound acquire exactly the same factor. -/
private lemma restrict {A B : ℝ} (w : Witness m α A B) (ha : 0 < α) (hc : 0 ≤ C)
    (hv : SampleComparison m α I C) (hl : L < U) (hi : Icc L U ⊆ I) : A ≤ C * B := by
  letI := w.finite
  letI := w.live
  let n := Fintype.card w.ι
  let e := (Fintype.equivFin w.ι).symm
  let x := w.x ∘ e
  let y := w.y ∘ e
  have he : SharpTransport.Moments m x y := by
    intro j hj
    exact (e.sum_comp (fun i => w.x i ^ j)).trans
      ((w.moments j hj).trans (e.sum_comp (fun i => w.y i ^ j)).symm)
  have hf := (finite_range x).union (finite_range y)
  obtain ⟨u, hu⟩ := hf.bddBelow
  obtain ⟨v, hv'⟩ := hf.bddAbove
  have huv : min u 0 < max v 1 :=
    (min_le_right _ _).trans_lt (zero_lt_one.trans_le (le_max_right _ _))
  obtain ⟨a, b, hb, hL, hU⟩ := WindowBest.fit hl huv
  let T (z : ℝ) := a + b*z
  have hT : Monotone T := fun _ _ ht => add_le_add le_rfl (mul_le_mul_of_nonneg_left ht hb.le)
  have inside (t : ℝ) (ht : t ∈ range x ∪ range y) : T t ∈ I := by
    apply hi
    rw [← hL, ← hU]
    exact hT.mapsTo_Icc ⟨(min_le_left _ _).trans (hu ht), (hv' ht).trans (le_max_left _ _)⟩
  let s := b ^ ((m : ℝ) + α)
  have hs : 0 < s := Real.rpow_pos_of_pos hb _
  have hd (i j : Fin n) :
      s * w.b (e j) - s * w.a (e i) ≤ |T (y j) - T (x i)| ^ ((m : ℝ) + α) := by
    unfold T
    rw [← mul_sub, add_sub_add_left_eq_sub, ← mul_sub, abs_mul, abs_of_pos hb,
      Real.mul_rpow hb.le (abs_nonneg _)]
    exact mul_le_mul_of_nonneg_left (w.cost (e i) (e j)) hs.le
  have ht (f : ℝ → ℝ) (h : Test m α f) :
      |∑ i, (f (T (y i)) - f (T (x i)))| ≤ s * B := by
    have hh := w.tests _ (pull hb a h)
    change |∑ i, (s⁻¹ * f (T (w.y i)) - s⁻¹ * f (T (w.x i)))| ≤ B at hh
    simp only [← mul_sub, ← Finset.mul_sum, abs_mul, abs_of_pos (inv_pos.mpr hs),
      inv_mul_le_iff₀ hs] at hh
    rw [← e.sum_comp (fun i => f (T (w.y i)) - f (T (w.x i)))] at hh
    exact hh
  have h := obstruction ha hc hv (T ∘ x) (T ∘ y) (fun i => s * w.a (e i))
    (fun i => s * w.b (e i)) (show 0 < n from Fintype.card_pos)
    (fun i => inside _ (Or.inl ⟨i, rfl⟩)) (fun i => inside _ (Or.inr ⟨i, rfl⟩))
    hd (WindowBest.moments a hb he) ht
  have hsum : (∑ i, (w.b (e i) - w.a (e i))) = A :=
    (e.sum_comp (fun i => w.b i - w.a i)).trans w.sum
  simp only [← mul_sub, ← Finset.mul_sum, hsum] at h
  rw [mul_left_comm C, mul_le_mul_iff_right₀ hs] at h
  exact h

/- The two limits are taken only after the comparison has been applied
   to the rescaled samples. In the second range the number of cells
   tends to infinity first, at a fixed internal mesh. -/
private lemma force_low (ha : 0 < α) (hb : α < 1) (hc : 0 ≤ C)
    (hv : SampleComparison 1 α I C) (hl : L < U) (hi : Icc L U ⊆ I) :
    low α ≤ C := by
  have h₂ : Tendsto (fun n : ℕ => 2*(n:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num)
  have hbound : 1 ≤ C * (1 / low α + 0) := by
    refine ge_of_tendsto (((tail_ratio hb).comp h₂).const_add (1/low α) |>.const_mul C) ?_
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    have h := restrict (alternating ha hn) ha hc hv hl hi
    rw [← mul_assoc] at h
    exact (le_mul_iff_one_le_left (by positivity : 0 < 2*(n:ℝ))).mp h
  have hl : 0 < low α := by unfold low; positivity
  rw [add_zero,← mul_div_assoc,mul_one,one_le_div hl] at hbound
  exact hbound

private lemma fixed_mesh (ha : 0 < α) (hb : α < 1) (hc : 0 ≤ C)
    (hv : SampleComparison 2 α I C) (hl : L < U) (hi : Icc L U ⊆ I) (N : ℕ) :
    (1-2*mesh (N+1))^((2:ℝ)+α) ≤ C * (1/high α + mesh (N+1)) := by
  have h := ((tail_ratio hb).comp (tendsto_natCast_atTop_atTop (R:=ℝ))).const_add (1/high α)
  rw [add_zero] at h
  refine ge_of_tendsto ((h.add_const (mesh (N+1))).const_mul C) ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have hh := restrict (repeated ha hn N) ha hc hv hl hi
  rw [← mul_assoc C,mul_comm (n:ℝ)] at hh
  exact (mul_le_mul_iff_left₀ (by positivity : 0 < (n:ℝ))).mp hh

private lemma force_high (ha : 0 < α) (hb : α < 1) (hc : 0 ≤ C)
    (hv : SampleComparison 2 α I C) (hl : L < U) (hi : Icc L U ⊆ I) :
    high α ≤ C := by
  have hh : Tendsto (fun n : ℕ => mesh (n+1)) atTop (𝓝 0) := by
    have h := tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (1/2:ℝ)
    rw [mul_zero] at h
    refine h.congr (fun n => ?_)
    simp only [mesh,Nat.cast_add,Nat.cast_one,one_div,mul_inv]
  have h := (hh.const_mul 2).const_sub 1
  rw [mul_zero,sub_zero] at h
  have ht := h.rpow_const (p:=(2:ℝ)+α) (Or.inl one_ne_zero)
  have hl := le_of_tendsto_of_tendsto' ht ((hh.const_add (1/high α)).const_mul C)
    (fixed_mesh ha hb hc hv hl hi)
  have hp : 0 < high α := by unfold high; positivity
  rw [Real.one_rpow,add_zero,← mul_div_assoc,mul_one,one_le_div hp] at hl
  exact hl

end Arrays

/-- Theorem 1.1 on equal-size empirical laws. Every interval of positive
length contains a closed subinterval as in the hypothesis. -/
theorem theorem_1_1_empirical {j : ℕ} (hj : j = 1 ∨ j = 2) {α : ℝ}
    (ha : 0 < α) (hb : α < 1) {I : Set ℝ} {L U : ℝ} (hl : L < U) (hi : Icc L U ⊆ I) :
    IsLeast {C : ℝ | 0 ≤ C ∧ SampleComparison j α I C} (K j (j + α)) := by
  refine ⟨⟨(theorem_1_1_constant hj ha hb.le).1.1, Arrays.admissible hj ha hb.le I⟩, ?_⟩
  rintro C ⟨hc, hv⟩
  rcases hj with rfl | rfl
  · rw [Nat.cast_one]
    change 2 * (1 + α) ≤ C
    rw [add_comm]
    exact Arrays.force_low ha hb hc hv hl hi
  · rw [Nat.cast_ofNat]
    change (2 + α - 1) * 2 ^ (2 + α + 1) ≤ C
    rw [show 2 + α - 1 = α + 1 by ring, show 2 + α + 1 = α + 3 by ring]
    exact Arrays.force_high ha hb hc hv hl hi

end Paper

#print axioms Paper.theorem_1_1_empirical
