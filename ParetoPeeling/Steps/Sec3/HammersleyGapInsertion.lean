import ParetoPeeling.Steps.Sec3.HammersleyUniformBoundaryAdjoint

/-! # Measurable gaps and Poisson insertion

No-intermediate-point events are measurable. The Poisson insertion identity
relates the weighted sum of right gaps to two independent arrival locations.
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal
namespace ParetoPeeling

/-- The absence of particles between two varying positions is measurable. -/
theorem FinitePointConfiguration.measurableSet_no_between : MeasurableSet {p : (FinitePointConfiguration ℝ × ℝ) × ℝ |
    ∀ z ∈ p.1.1.points, p.1.2 < z → p.2 ≤ z} := by
  have heq : {p : (FinitePointConfiguration ℝ × ℝ) × ℝ |
      ∀ z ∈ p.1.1.points, p.1.2 < z → p.2 ≤ z} =
      {p | ¬ ∃ z ∈ p.1.1.points, p.1.2 < z} ∪
        {p | p.2 ≤ FinitePointConfiguration.successor p.1} := by
    ext p
    simp only [mem_setOf_eq, mem_union]
    by_cases he : ∃ z ∈ p.1.1.points, p.1.2 < z
    · simp only [he, not_true_eq_false, false_or]
      have hsucc := (FinitePointConfiguration.successor_eq_iff p.1.1 p.1.2
        (FinitePointConfiguration.successor p.1)).mp ⟨he, rfl⟩
      constructor
      · intro h
        exact h _ hsucc.1 hsucc.2.1
      · intro h z hz hxz
        exact h.trans (hsucc.2.2 z hz hxz)
    · simp only [he, not_false_eq_true, true_or, iff_true]
      intro z hz hxz
      exact (he ⟨z, hz, hxz⟩).elim
  rw [heq]
  exact (FinitePointConfiguration.measurableSet_exists_right.compl.preimage measurable_fst).union
    (measurableSet_le measurable_snd (FinitePointConfiguration.measurable_successor.comp measurable_fst))

/-- The ordered gap event is measurable. -/
theorem FinitePointConfiguration.measurableSet_gap : MeasurableSet {p : (FinitePointConfiguration ℝ × ℝ) × ℝ |
    p.1.2 < p.2 ∧ ∀ z ∈ p.1.1.points, p.1.2 < z → p.2 ≤ z} := by
  exact (measurableSet_lt (measurable_snd.comp measurable_fst) measurable_snd).inter FinitePointConfiguration.measurableSet_no_between


open Classical in
/-- A bounded-interval gap integral is a measurable function of point and configuration. -/
theorem FinitePointConfiguration.measurable_gap_integral (L : ℝ) (f : FinitePointConfiguration ℝ → ℝ) (hf : Measurable f) :
    Measurable (fun p : ℝ × FinitePointConfiguration ℝ =>
      ∫ y in Ioc 0 L, if p.1 < y ∧ ∀ z ∈ p.2.points, p.1 < z → y ≤ z then f p.2 else 0) := by
  classical
  let S : (ℝ × FinitePointConfiguration ℝ) × ℝ → (FinitePointConfiguration ℝ × ℝ) × ℝ :=
    fun p => ((p.1.2, p.1.1), p.2)
  have hS : Measurable S := by fun_prop
  have hc : MeasurableSet {p : (ℝ × FinitePointConfiguration ℝ) × ℝ |
      p.1.1 < p.2 ∧ ∀ z ∈ p.1.2.points, p.1.1 < z → p.2 ≤ z} :=
    hS FinitePointConfiguration.measurableSet_gap
  have hm : Measurable (fun p : (ℝ × FinitePointConfiguration ℝ) × ℝ =>
      if p.1.1 < p.2 ∧ ∀ z ∈ p.1.2.points, p.1.1 < z → p.2 ≤ z then f p.1.2 else 0) :=
    Measurable.ite hc (hf.comp (measurable_snd.comp measurable_fst)) measurable_const
  exact (hm.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Ioc 0 L))).measurable


open Classical in
/-- A gap integral of a bounded observable is bounded by interval length. -/
theorem FinitePointConfiguration.norm_gap_integral_le (L C : ℝ) (hL : 0 ≤ L) (f : FinitePointConfiguration ℝ → ℝ)
    (hbound : ∀ A, ‖f A‖ ≤ C) (p : ℝ × FinitePointConfiguration ℝ) :
    ‖∫ y in Ioc 0 L, if p.1 < y ∧ ∀ z ∈ p.2.points, p.1 < z → y ≤ z then f p.2 else 0‖ ≤
      C * L := by
  classical
  have hC : 0 ≤ C := (norm_nonneg (f ⟨∅⟩)).trans (hbound ⟨∅⟩)
  have hfin : (volume : Measure ℝ) (Ioc 0 L) < ∞ := by
    rw [Real.volume_Ioc]
    exact ENNReal.ofReal_lt_top
  have h := norm_setIntegral_le_of_norm_le_const_ae (C := C) hfin
    (f := fun y : ℝ => if p.1 < y ∧ ∀ z ∈ p.2.points, p.1 < z → y ≤ z then f p.2 else 0)
    (Filter.Eventually.of_forall fun y => by
      split_ifs
      · exact hbound p.2
      · simpa using hC)
  simpa [measureReal_def, Real.volume_Ioc, ENNReal.toReal_ofReal hL] using h


open Classical in
/-- Poisson insertion relates weighted point-gap sums to two arrival positions. -/
theorem poisson_uniform_gap_insertion (L rate : ℝ) (hL : 0 < L) (hrate : 0 < rate)
    (f : FinitePointConfiguration ℝ → ℝ) (C : ℝ)
    (hf : Measurable f) (hbound : ∀ A, ‖f A‖ ≤ C) :
    let ν := realIntervalLaw L
    let r : ℝ≥0 := ⟨rate * L, mul_nonneg hrate.le hL.le⟩
    (∫ A : FinitePointConfiguration ℝ, ∑ x ∈ A.points,
      (∫ y in Ioc 0 L, if x < y ∧ ∀ z ∈ A.points, x < z → y ≤ z then f A else 0)
      ∂(poissonConfigurationLaw r ν)) =
    rate * ∫ A : FinitePointConfiguration ℝ, (∫ x in Ioc 0 L, ∫ y in Ioc 0 L,
      if x < y ∧ ∀ z ∈ A.points, x < z → y ≤ z then
        f (FinitePointConfiguration.insertPoint (A, x)) else 0)
      ∂(poissonConfigurationLaw r ν) := by
  classical
  dsimp only
  let ν := realIntervalLaw L
  let r : ℝ≥0 := ⟨rate * L, mul_nonneg hrate.le hL.le⟩
  let μ := poissonConfigurationLaw r ν
  haveI : IsProbabilityMeasure ν := realIntervalLaw_isProbabilityMeasure hL
  let Φ : ℝ × FinitePointConfiguration ℝ → ℝ := fun p =>
    ∫ y in Ioc 0 L, if p.1 < y ∧ ∀ z ∈ p.2.points, p.1 < z → y ≤ z then f p.2 else 0
  have hΦ : Measurable Φ := FinitePointConfiguration.measurable_gap_integral L f hf
  have hΦbound : ∀ p, ‖Φ p‖ ≤ C * L :=
    FinitePointConfiguration.norm_gap_integral_le L C hL.le f hbound
  have h := poissonConfigurationLaw_mecke r ν (realIntervalLaw_singleton L) Φ (C * L) hΦ hΦbound
  change (∫ A : FinitePointConfiguration ℝ, ∑ x ∈ A.points, Φ (x, A) ∂μ) =
    rate * ∫ A : FinitePointConfiguration ℝ, (∫ x in Ioc 0 L, ∫ y in Ioc 0 L,
      if x < y ∧ ∀ z ∈ A.points, x < z → y ≤ z then
        f (FinitePointConfiguration.insertPoint (A, x)) else 0) ∂μ
  rw [h]
  calc
    _ = ∫ A : FinitePointConfiguration ℝ, (rate * L) *
        (∫ x, Φ (x, FinitePointConfiguration.insertPoint (A, x)) ∂ν) ∂μ := by
      rw [integral_const_mul]
      rfl
    _ = ∫ A : FinitePointConfiguration ℝ, rate *
        (∫ x in Ioc 0 L, Φ (x, FinitePointConfiguration.insertPoint (A, x))) ∂μ := by
      apply integral_congr_ae
      filter_upwards with A
      exact integral_realIntervalLaw_scale L rate hL _
    _ = _ := by
      rw [integral_const_mul]
      congr 1
      apply integral_congr_ae
      filter_upwards with A
      apply setIntegral_congr_fun measurableSet_Ioc
      intro x hx
      dsimp only [Φ, Prod.fst, Prod.snd]
      apply setIntegral_congr_fun measurableSet_Ioc
      intro y hy
      dsimp only
      have heq : (∀ z ∈ (FinitePointConfiguration.insertPoint (A, x)).points, x < z → y ≤ z) ↔
          ∀ z ∈ A.points, x < z → y ≤ z := by
        simp [FinitePointConfiguration.insertPoint]
      by_cases hc : x < y ∧ ∀ z ∈ A.points, x < z → y ≤ z
      · rw [if_pos ⟨hc.1, heq.mpr hc.2⟩, if_pos hc]
      · rw [if_neg (fun h => hc ⟨h.1, heq.mp h.2⟩), if_neg hc]


open Classical in
/-- The insertion integral equals the expected weighted sum of right gaps. -/
theorem poisson_uniform_weightedRightGaps (L rate : ℝ) (hL : 0 < L) (hrate : 0 < rate)
    (f : FinitePointConfiguration ℝ → ℝ) (C : ℝ)
    (hf : Measurable f) (hbound : ∀ A, ‖f A‖ ≤ C) :
    let ν := realIntervalLaw L
    let r : ℝ≥0 := ⟨rate * L, mul_nonneg hrate.le hL.le⟩
    (∫ A : FinitePointConfiguration ℝ,
      f A * (L - (if h : A.points.Nonempty then A.points.min' h else L))
      ∂(poissonConfigurationLaw r ν)) =
    rate * ∫ A : FinitePointConfiguration ℝ, (∫ x in Ioc 0 L, ∫ y in Ioc 0 L,
      if x < y ∧ ∀ z ∈ A.points, x < z → y ≤ z then
        f (FinitePointConfiguration.insertPoint (A, x)) else 0)
      ∂(poissonConfigurationLaw r ν) := by
  classical
  dsimp only
  let ν := realIntervalLaw L
  let r : ℝ≥0 := ⟨rate * L, mul_nonneg hrate.le hL.le⟩
  let μ := poissonConfigurationLaw r ν
  haveI : IsProbabilityMeasure ν := realIntervalLaw_isProbabilityMeasure hL
  have h := poisson_uniform_gap_insertion L rate hL hrate f C hf hbound
  change (∫ A : FinitePointConfiguration ℝ,
      f A * (L - (if h : A.points.Nonempty then A.points.min' h else L)) ∂μ) = _
  rw [← h]
  apply integral_congr_ae
  filter_upwards [poissonConfigurationLaw_ae_mem_interval L ν (realIntervalLaw_ae_mem L) r] with A hA
  have hs (x : ℝ) (hx : x ∈ A.points) :
      (∫ y in Ioc 0 L, if x < y ∧ ∀ z ∈ A.points, x < z → y ≤ z then f A else 0) =
        f A * hammersleyRightGap A.points x L := by
    have hx0 : 0 < x := (hA x hx).1
    have hxL : x ≤ L := (hA x hx).2
    have hfun : (fun y : ℝ => if x < y ∧ ∀ z ∈ A.points, x < z → y ≤ z then f A else 0) =
        (Ioi x).indicator (fun y => if ∀ z ∈ A.points, x < z → y ≤ z then f A else 0) := by
      funext y
      by_cases hxy : x < y <;> simp [hxy]
    have hinter : Ioc 0 L ∩ Ioi x = Ioc x L := by
      ext y
      simp only [mem_inter_iff, mem_Ioc, mem_Ioi]
      constructor
      · rintro ⟨⟨_, hyL⟩, hxy⟩
        exact ⟨hxy, hyL⟩
      · rintro ⟨hxy, hyL⟩
        exact ⟨⟨hx0.trans hxy, hyL⟩, hxy⟩
    rw [hfun, setIntegral_indicator measurableSet_Ioi, hinter]
    have hfactor : (fun y : ℝ => if ∀ z ∈ A.points, x < z → y ≤ z then f A else 0) =
        fun y => f A * (if ∀ z ∈ A.points, x < z → y ≤ z then (1 : ℝ) else 0) := by
      funext y
      split_ifs <;> simp
    rw [hfactor, integral_const_mul, integral_hammersleyRightGap A.points x L hxL
      (fun z hz => (hA z hz).2)]
  have hsum : (∑ x ∈ A.points, (∫ y in Ioc 0 L,
      if x < y ∧ ∀ z ∈ A.points, x < z → y ≤ z then f A else 0)) =
      f A * ∑ x ∈ A.points, hammersleyRightGap A.points x L := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun x hx => hs x hx
  rw [hsum]
  have hpart := sum_hammersleyRightGap_add_left A.points L
  congr 1
  linarith

end ParetoPeeling
