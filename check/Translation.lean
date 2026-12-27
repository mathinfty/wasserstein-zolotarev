import Statements

/-!
# A prescribed common mean in Theorem 1.3

Translation acts on all couplings and on the entire class of test
functions. No choice of an optimal coupling or test is needed.
-/

open MeasureTheory Set

noncomputable section
namespace Paper

/-- Two laws with common mean c, variances V and U and a given quadratic cost. -/
structure PrescribedAt (c V U h : ℝ) (μ ν : Measure ℝ) : Prop where
  left : IsProbabilityMeasure μ
  right : IsProbabilityMeasure ν
  moment_left : HasMoment 2 μ
  moment_right : HasMoment 2 ν
  mean_left : (∫ z, z ∂μ) = c
  mean_right : (∫ z, z ∂ν) = c
  var_left : (∫ z, (z - c)^2 ∂μ) = V
  var_right : (∫ z, (z - c)^2 ∂ν) = U
  cost : WReal 2 μ ν = V + U - 2 * h

namespace Translation

open SharpTransport.Bounds.Fractional
variable {c V U h : ℝ} {μ ν : Measure ℝ}

private def shift (a : ℝ) (μ : Measure ℝ) := μ.map (fun z => z + a)

private lemma meas (a : ℝ) : Measurable (fun z : ℝ => z + a) :=
  measurable_id.add measurable_const

private lemma cancel (a : ℝ) (μ : Measure ℝ) : shift (-a) (shift a μ) = μ := by
  rw [shift, shift, Measure.map_map (meas (-a)) (meas a)]
  simp [Function.comp_def]

private lemma atoms {n : ℕ} (a : ℝ) (p : Atoms n μ) : Atoms n (shift a μ) := by
  classical
  obtain ⟨S, hs, hx⟩ := p
  let T := S.image (fun z => z + a)
  refine ⟨T, Finset.card_image_le.trans hs, ?_⟩
  apply (ae_map_iff (meas a).aemeasurable T.measurableSet).mpr
  filter_upwards [hx] with z hz
  exact Finset.mem_image_of_mem _ hz

private lemma costs_subset (a : ℝ) (μ ν : Measure ℝ) :
    costs 2 μ ν ⊆ costs 2 (shift a μ) (shift a ν) := by
  rintro z ⟨π, hp, h₁, h₂, rfl⟩
  let T (p : ℝ × ℝ) := (p.1 + a, p.2 + a)
  have ht : Measurable T :=
    ((meas a).comp measurable_fst).prodMk ((meas a).comp measurable_snd)
  letI := hp
  refine ⟨π.map T, Measure.isProbabilityMeasure_map ht.aemeasurable, ?_, ?_, ?_⟩
  · rw [Measure.map_map measurable_fst ht, shift, ← h₁, Measure.map_map (meas a) measurable_fst]
    rfl
  · rw [Measure.map_map measurable_snd ht, shift, ← h₂, Measure.map_map (meas a) measurable_snd]
    rfl
  rw [integral_map ht.aemeasurable
    (continuous_cost (by norm_num : 0 ≤ (2 : ℝ))).aestronglyMeasurable]
  simp only [T, add_sub_add_right_eq_sub]

private lemma cost (a : ℝ) (μ ν : Measure ℝ) :
    WReal 2 (shift a μ) (shift a ν) = WReal 2 μ ν := by
  apply congrArg sInf
  have h' := costs_subset (-a) (shift a μ) (shift a ν)
  rw [cancel, cancel] at h'
  exact Subset.antisymm h' (costs_subset a μ ν)

private lemma test_subset (a : ℝ) (μ ν : Measure ℝ) :
    differences 1 1 (shift a μ) (shift a ν) ⊆ differences 1 1 μ ν := by
  rintro z ⟨f, hf, rfl⟩
  refine ⟨fun t => f (t + a), ⟨hf.1.comp (contDiff_id.add contDiff_const), ?_⟩, ?_⟩
  · intro u v
    rw [iteratedDeriv_comp_add_const]
    simpa only [add_sub_add_right_eq_sub] using hf.2 (u + a) (v + a)
  rw [shift, shift, integral_map (meas a).aemeasurable hf.1.continuous.aestronglyMeasurable,
    integral_map (meas a).aemeasurable hf.1.continuous.aestronglyMeasurable]

private lemma dist (a : ℝ) (μ ν : Measure ℝ) :
    TestDist (Holder 1 1) (shift a μ) (shift a ν) = TestDist (Holder 1 1) μ ν := by
  apply congrArg sSup
  have h' := test_subset (-a) (shift a μ) (shift a ν)
  rw [cancel, cancel] at h'
  exact Subset.antisymm (test_subset a μ ν) h'

private lemma moments (a : ℝ) [IsProbabilityMeasure μ] (hm : HasMoment 2 μ)
    (he : (∫ z, z ∂μ) = c) (hv : (∫ z, (z - c)^2 ∂μ) = V) :
    HasMoment 2 (shift a μ) ∧ (∫ z, z ∂shift a μ) = c + a ∧
      (∫ z, (z - (c + a))^2 ∂shift a μ) = V := by
  have h₁ : Integrable (fun z : ℝ => z) μ := by
    simpa only [pow_one] using FiniteMoment.integrable hm (j := 1) (by norm_num)
  have h₂ : Integrable (fun z : ℝ => z ^ 2) μ :=
    FiniteMoment.integrable hm (j := 2) (by norm_num)
  refine ⟨?_, ?_, ?_⟩
  · apply (integrable_map_measure
      (continuous_moment (by norm_num : 0 ≤ (2 : ℝ))).aestronglyMeasurable
      (meas a).aemeasurable).mpr
    simp only [Function.comp_def, Real.rpow_two, sq_abs]
    have hpoly := (h₂.add (h₁.const_mul (2*a))).add (integrable_const (μ := μ) (a^2))
    convert hpoly using 1
    ext z
    simp only [Pi.add_apply]
    ring
  · rw [shift, integral_map (meas a).aemeasurable continuous_id'.aestronglyMeasurable,
      integral_add h₁ (integrable_const _), he, integral_const]
    simp
  · have ht : Continuous (fun z : ℝ => (z - (c + a))^2) := by fun_prop
    rw [shift, integral_map (meas a).aemeasurable ht.aestronglyMeasurable]
    simpa only [add_sub_add_right_eq_sub] using hv

private lemma slide (a : ℝ) (p : PrescribedAt c V U h μ ν) :
    PrescribedAt (c + a) V U h (shift a μ) (shift a ν) := by
  letI := p.left
  letI := p.right
  obtain ⟨h₁, h₂, h₃⟩ := moments a p.moment_left p.mean_left p.var_left
  obtain ⟨k₁, k₂, k₃⟩ := moments a p.moment_right p.mean_right p.var_right
  exact ⟨Measure.isProbabilityMeasure_map (meas a).aemeasurable,
    Measure.isProbabilityMeasure_map (meas a).aemeasurable, h₁, k₁, h₂, k₂, h₃, k₃,
    (cost a μ ν).trans p.cost⟩

private lemma center (p : PrescribedAt c V U h μ ν) :
    Prescribed V U h (shift (-c) μ) (shift (-c) ν) := by
  have q := slide (-c) p
  rw [add_neg_cancel] at q
  exact ⟨q.left, q.right, q.moment_left, q.moment_right, q.mean_left, q.mean_right,
    by simpa only [sub_zero] using q.var_left, by simpa only [sub_zero] using q.var_right, q.cost⟩

private lemma move (a : ℝ) (p : Prescribed V U h μ ν) :
    PrescribedAt a V U h (shift a μ) (shift a ν) := by
  have q : PrescribedAt 0 V U h μ ν :=
    ⟨p.left, p.right, p.moment_left, p.moment_right, p.mean_left, p.mean_right,
      by simpa only [sub_zero] using p.var_left, by simpa only [sub_zero] using p.var_right, p.cost⟩
  simpa only [zero_add] using slide a q

end Translation

open Translation

/-- The bounds and strictness hold at any specified common mean. -/
theorem theorem_1_3_bounds_at {c V U h : ℝ} (hV : 0 < V) (hU : 0 < U) (hh : 0 < h)
    (hlt : h < Real.sqrt (V * U)) {μ ν : Measure ℝ} (p : PrescribedAt c V U h μ ν) :
    lower V U h ≤ TestDist (Holder 1 1) μ ν ∧ TestDist (Holder 1 1) μ ν < upper V U h := by
  simpa only [Translation.dist] using theorem_1_3_bounds hV hU hh hlt (center p)

/-- Two atoms per law suffice for the minimum at any common mean. -/
theorem theorem_1_3_minimum_at (c : ℝ) {V U h : ℝ} (hV : 0 < V) (hU : 0 < U) (hh : 0 < h)
    (hlt : h < Real.sqrt (V * U)) :
    ∃ μ ν : Measure ℝ, PrescribedAt c V U h μ ν ∧ Atoms 2 μ ∧ Atoms 2 ν ∧
      TestDist (Holder 1 1) μ ν = lower V U h := by
  obtain ⟨μ, ν, p, hm, hn, he⟩ := theorem_1_3_minimum hV hU hh hlt
  exact ⟨_, _, move c p, atoms c hm, atoms c hn, (Translation.dist c μ ν).trans he⟩

/-- Three atoms per law suffice to approach the supremum at any common mean. -/
theorem theorem_1_3_supremum_at (c : ℝ) {V U h : ℝ} (hV : 0 < V) (hU : 0 < U) (hh : 0 < h)
    (hlt : h < Real.sqrt (V * U)) {b : ℝ} (hb : b < upper V U h) :
    ∃ μ ν : Measure ℝ, PrescribedAt c V U h μ ν ∧ Atoms 3 μ ∧ Atoms 3 ν ∧
      b < TestDist (Holder 1 1) μ ν := by
  obtain ⟨μ, ν, p, hm, hn, he⟩ := theorem_1_3_supremum hV hU hh hlt hb
  exact ⟨_, _, move c p, atoms c hm, atoms c hn, by rwa [Translation.dist]⟩

/-- The boundary value, including zero variances, at any common mean. -/
theorem theorem_1_3_boundary_at (c : ℝ) {V U : ℝ} (hV : 0 ≤ V) (hU : 0 ≤ U) :
    (∃ μ ν : Measure ℝ, PrescribedAt c V U (Real.sqrt (V * U)) μ ν) ∧
    ∀ μ ν : Measure ℝ, PrescribedAt c V U (Real.sqrt (V * U)) μ ν →
      TestDist (Holder 1 1) μ ν = |V - U| / 2 := by
  obtain ⟨⟨μ, ν, p⟩, hval⟩ := theorem_1_3_boundary hV hU
  refine ⟨⟨_, _, move c p⟩, fun _ _ q => ?_⟩
  simpa only [Translation.dist] using hval _ _ (center q)

end Paper

#print axioms Paper.theorem_1_3_bounds_at
#print axioms Paper.theorem_1_3_minimum_at
#print axioms Paper.theorem_1_3_supremum_at
#print axioms Paper.theorem_1_3_boundary_at
