import ParetoPeeling.Steps.Corrected.GeneralCorollariesViscosity

/-! # Local factors for Theorem B: primitives on a bounded open interval

A bounded positive continuous factor `α` on a bounded open interval `Ioo a b` is extended by `1`
outside the interval. Its primitive from a base point `s ∈ Ioo a b` is then a global strictly
increasing homeomorphism of `ℝ` (affine outside the interval), differentiable with derivative `α`
at every point of the interval. This is the global coordinatewise homeomorphism of the
local-factor argument for Theorem B. -/

open Set MeasureTheory Filter Topology

namespace ParetoPeeling

/-- A bounded positive continuous factor on the bounded open interval `Ioo a b`, with a base
point `s` of its primitive in the interval. Nothing is assumed at the endpoints or outside. -/
structure LocalFactor (α : ℝ → ℝ) (a b s : ℝ) : Prop where
  mem : s ∈ Ioo a b
  cont : ContinuousOn α (Ioo a b)
  pos : ∀ r ∈ Ioo a b, 0 < α r
  bdd : ∃ M : ℝ, ∀ r ∈ Ioo a b, α r ≤ M

/-- The extension of a local factor by `1` outside the interval. -/
noncomputable def localExt (α : ℝ → ℝ) (a b : ℝ) : ℝ → ℝ :=
  (Ioo a b).piecewise α fun _ => 1

/-- The primitive of the extended factor from the base point `s`. -/
noncomputable def localPrim (α : ℝ → ℝ) (a b s : ℝ) (x : ℝ) : ℝ :=
  ∫ u in s..x, localExt α a b u

theorem localExt_of_mem {α : ℝ → ℝ} {a b r : ℝ} (h : r ∈ Ioo a b) :
    localExt α a b r = α r :=
  Set.piecewise_eq_of_mem _ _ _ h

theorem localExt_of_notMem {α : ℝ → ℝ} {a b r : ℝ} (h : r ∉ Ioo a b) :
    localExt α a b r = 1 :=
  Set.piecewise_eq_of_notMem _ _ _ h

theorem notMem_pair_of_mem {a b t : ℝ} (ht : t ∈ Ioo a b) : t ∉ ({a, b} : Set ℝ) := by
  rintro (h | h)
  · exact absurd ht.1 (by rw [h]; exact lt_irrefl _)
  · exact absurd ht.2 (by rw [h]; exact lt_irrefl _)

namespace LocalFactor

variable {α : ℝ → ℝ} {a b s : ℝ} (hF : LocalFactor α a b s)
include hF

theorem localExt_pos (r : ℝ) : 0 < localExt α a b r := by
  by_cases h : r ∈ Ioo a b
  · rw [localExt_of_mem h]; exact hF.pos r h
  · rw [localExt_of_notMem h]; exact one_pos

theorem localExt_le : ∃ M : ℝ, ∀ r, localExt α a b r ≤ M := by
  obtain ⟨M, hM⟩ := hF.bdd
  refine ⟨max M 1, fun r => ?_⟩
  by_cases h : r ∈ Ioo a b
  · rw [localExt_of_mem h]; exact (hM r h).trans (le_max_left _ _)
  · rw [localExt_of_notMem h]; exact le_max_right _ _

theorem measurable_localExt : Measurable (localExt α a b) :=
  hF.cont.measurable_piecewise continuousOn_const measurableSet_Ioo

theorem localExt_intervalIntegrable (x y : ℝ) :
    IntervalIntegrable (localExt α a b) volume x y := by
  obtain ⟨M, hM⟩ := hF.localExt_le
  rw [intervalIntegrable_iff]
  refine Measure.integrableOn_of_bounded (M := M) ?_ hF.measurable_localExt.aestronglyMeasurable
    (ae_of_all _ fun r => ?_)
  · simp
  · rw [Real.norm_eq_abs, abs_of_pos (hF.localExt_pos r)]
    exact hM r

theorem continuous_localPrim : Continuous (localPrim α a b s) :=
  intervalIntegral.continuous_primitive hF.localExt_intervalIntegrable s

theorem localPrim_strictMono : StrictMono (localPrim α a b s) := by
  intro x y hxy
  have h := intervalIntegral.integral_interval_sub_left (a := s) (b := y) (c := x)
    (f := localExt α a b) (μ := volume) (hF.localExt_intervalIntegrable s y)
    (hF.localExt_intervalIntegrable s x)
  have hpos := intervalIntegral.intervalIntegral_pos_of_pos
    (hF.localExt_intervalIntegrable x y) hF.localExt_pos hxy
  unfold localPrim
  linarith

theorem localPrim_of_ge {x : ℝ} (hx : b ≤ x) :
    localPrim α a b s x = localPrim α a b s b + (x - b) := by
  unfold localPrim
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hF.localExt_intervalIntegrable s b) (hF.localExt_intervalIntegrable b x)]
  congr 1
  rw [intervalIntegral.integral_congr (g := fun _ => (1 : ℝ))]
  · simp
  · intro r hr
    rw [Set.uIcc_of_le hx] at hr
    exact localExt_of_notMem fun h => absurd hr.1 (not_le.2 h.2)

theorem localPrim_of_le {x : ℝ} (hx : x ≤ a) :
    localPrim α a b s x = localPrim α a b s a + (x - a) := by
  unfold localPrim
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hF.localExt_intervalIntegrable s a) (hF.localExt_intervalIntegrable a x)]
  congr 1
  rw [intervalIntegral.integral_congr (g := fun _ => (1 : ℝ))]
  · simp
  · intro r hr
    rw [Set.uIcc_of_ge hx] at hr
    exact localExt_of_notMem fun h => absurd hr.2 (not_le.2 h.1)

theorem localPrim_surjective : Function.Surjective (localPrim α a b s) := by
  apply hF.continuous_localPrim.surjective
  · have h : Tendsto (fun x : ℝ => localPrim α a b s b + (x - b)) atTop atTop := by
      apply tendsto_atTop_add_const_left
      exact tendsto_atTop_add_const_right _ _ tendsto_id
    exact h.congr' ((eventually_ge_atTop b).mono fun x hx => (hF.localPrim_of_ge hx).symm)
  · have h : Tendsto (fun x : ℝ => localPrim α a b s a + (x - a)) atBot atBot := by
      apply tendsto_atBot_add_const_left
      exact tendsto_atBot_add_const_right _ _ tendsto_id
    exact h.congr' ((eventually_le_atBot a).mono fun x hx => (hF.localPrim_of_le hx).symm)

/-- The global increasing homeomorphism of `ℝ` given by the primitive of the extended factor. -/
noncomputable def homeo : ℝ ≃ₜ ℝ :=
  (hF.localPrim_strictMono.orderIsoOfSurjective _ hF.localPrim_surjective).toHomeomorph

@[simp] theorem homeo_apply (x : ℝ) : hF.homeo x = localPrim α a b s x := rfl

theorem continuousAt_localExt {t : ℝ} (ht : t ∉ ({a, b} : Set ℝ)) :
    ContinuousAt (localExt α a b) t := by
  by_cases h : t ∈ Ioo a b
  · have h1 : ContinuousAt α t := hF.cont.continuousAt (Ioo_mem_nhds h.1 h.2)
    exact h1.congr (Filter.eventually_of_mem (Ioo_mem_nhds h.1 h.2)
      fun y hy => (localExt_of_mem hy).symm)
  · have hta : t ≠ a := fun e => ht (Or.inl e)
    have htb : t ≠ b := fun e => ht (Or.inr e)
    rcases lt_or_gt_of_ne hta with h1 | h1
    · refine (continuousAt_const (y := (1 : ℝ))).congr ?_
      filter_upwards [Iio_mem_nhds h1] with y hy
      exact (localExt_of_notMem fun hh => absurd hy (not_lt.2 hh.1.le)).symm
    · have h2 : b < t := by
        rcases lt_or_gt_of_ne htb with h3 | h3
        · exact absurd ⟨h1, h3⟩ h
        · exact h3
      refine (continuousAt_const (y := (1 : ℝ))).congr ?_
      filter_upwards [Ioi_mem_nhds h2] with y hy
      exact (localExt_of_notMem fun hh => absurd hy (not_lt.2 hh.2.le)).symm

theorem hasDerivAt_localPrim {t : ℝ} (ht : t ∉ ({a, b} : Set ℝ)) :
    HasDerivAt (localPrim α a b s) (localExt α a b t) t :=
  intervalIntegral.integral_hasDerivAt_right (hF.localExt_intervalIntegrable s t)
    hF.measurable_localExt.stronglyMeasurable.stronglyMeasurableAtFilter
    (hF.continuousAt_localExt ht)

theorem hasDerivAt_homeo {t : ℝ} (ht : t ∈ Ioo a b) :
    HasDerivAt hF.homeo (α t) t := by
  have h := hF.hasDerivAt_localPrim (notMem_pair_of_mem ht)
  rwa [localExt_of_mem ht] at h

theorem hasDerivAt_homeo_symm {y : ℝ} (hy : hF.homeo.symm y ∈ Ioo a b) :
    HasDerivAt hF.homeo.symm (α (hF.homeo.symm y))⁻¹ y := by
  apply HasDerivAt.of_local_left_inverse hF.homeo.symm.continuous.continuousAt
    (hF.hasDerivAt_homeo hy) (ne_of_gt (hF.pos _ hy))
  exact Filter.Eventually.of_forall fun z => hF.homeo.apply_symm_apply z

end LocalFactor

/-- A coordinatewise map is differentiable at a point when its two factors are. -/
theorem coordinateMap_differentiableAt {A B : ℝ → ℝ} {x : Plane}
    (hA : DifferentiableAt ℝ A (x 0)) (hB : DifferentiableAt ℝ B (x 1)) :
    DifferentiableAt ℝ (fun y : Plane => pt (A (y 0)) (B (y 1))) x := by
  apply (differentiableAt_piLp 2).2
  intro i
  fin_cases i
  · exact hA.comp x (PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 x 0).differentiableAt
  · exact hB.comp x (PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 x 1).differentiableAt

end ParetoPeeling
