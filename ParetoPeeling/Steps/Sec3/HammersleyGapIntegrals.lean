import ParetoPeeling.Steps.Sec3.HammersleyGaps

/-! # Integral identities for particle gaps

Lebesgue integrals of no-intermediate-particle indicators equal the gap
lengths. Together the boundary and interior gaps partition the interval.
-/

open MeasureTheory Set
namespace ParetoPeeling

open Classical in
/-- The no-intermediate-particle integral is the next right gap. -/
theorem integral_hammersleyRightGap (A : Finset ℝ) (x L : ℝ) (hxL : x ≤ L)
    (hbound : ∀ z ∈ A, z ≤ L) :
    (∫ y in Ioc x L, if ∀ z ∈ A, x < z → y ≤ z then (1 : ℝ) else 0) =
      hammersleyRightGap A x L := by
  classical
  let R := A.filter (fun z => x < z)
  by_cases hR : R.Nonempty
  · let a := R.min' hR
    have ha : a ∈ A ∧ x < a := Finset.mem_filter.mp (Finset.min'_mem R hR)
    have haL : a ≤ L := hbound a ha.1
    have heq (y : ℝ) : (∀ z ∈ A, x < z → y ≤ z) ↔ y ≤ a := by
      constructor
      · intro h
        exact h a ha.1 ha.2
      · intro h z hz hxz
        exact h.trans (Finset.min'_le R z (Finset.mem_filter.mpr ⟨hz, hxz⟩))
    have hfun : (fun y : ℝ => if ∀ z ∈ A, x < z → y ≤ z then (1 : ℝ) else 0) =
        (Iic a).indicator (fun _ => (1 : ℝ)) := by
      funext y
      simp only [heq y, Set.indicator_apply, mem_Iic]
    rw [hfun, setIntegral_indicator measurableSet_Iic, Set.Ioc_inter_Iic, min_eq_right haL,
      setIntegral_const, measureReal_def, Real.volume_Ioc,
      ENNReal.toReal_ofReal (sub_nonneg.mpr ha.2.le)]
    change (a - x) • (1 : ℝ) = _
    simp only [smul_eq_mul, mul_one]
    change a - x = (if h : R.Nonempty then R.min' h - x else L - x)
    rw [dif_pos hR]
  · have hnone : ∀ z ∈ A, ¬ x < z := by
      intro z hz hxz
      exact hR ⟨z, Finset.mem_filter.mpr ⟨hz, hxz⟩⟩
    have hfun : (fun y : ℝ => if ∀ z ∈ A, x < z → y ≤ z then (1 : ℝ) else 0) = fun _ => 1 := by
      funext y
      apply if_pos
      intro z hz hxz
      exact (hnone z hz hxz).elim
    rw [hfun, setIntegral_const, measureReal_def, Real.volume_Ioc,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hxL)]
    change (L - x) • (1 : ℝ) = _
    simp only [smul_eq_mul, mul_one]
    change L - x = (if h : R.Nonempty then R.min' h - x else L - x)
    rw [dif_neg hR]


open Classical in
/-- The no-particle-to-the-left integral is the left boundary gap. -/
theorem integral_hammersleyLeftGap (A : Finset ℝ) (L : ℝ) (hL : 0 ≤ L)
    (hbound : ∀ z ∈ A, 0 < z ∧ z ≤ L) :
    (∫ x in Ioc 0 L, if ∀ z ∈ A, x < z then (1 : ℝ) else 0) =
      if h : A.Nonempty then A.min' h else L := by
  classical
  by_cases hA : A.Nonempty
  · let a := A.min' hA
    have ha : a ∈ A := Finset.min'_mem A hA
    have ha0 : 0 < a := (hbound a ha).1
    have haL : a ≤ L := (hbound a ha).2
    have heq (x : ℝ) : (∀ z ∈ A, x < z) ↔ x < a := by
      constructor
      · intro h
        exact h a ha
      · intro h z hz
        exact lt_of_lt_of_le h (Finset.min'_le A z hz)
    have hfun : (fun x : ℝ => if ∀ z ∈ A, x < z then (1 : ℝ) else 0) =
        (Iio a).indicator (fun _ => (1 : ℝ)) := by
      funext x
      simp only [heq x, Set.indicator_apply, mem_Iio]
    have hinter : Ioc 0 L ∩ Iio a = Ioo 0 a := by
      ext x
      simp only [mem_inter_iff, mem_Ioc, mem_Iio, mem_Ioo]
      constructor
      · rintro ⟨⟨hx0, _⟩, hxa⟩
        exact ⟨hx0, hxa⟩
      · rintro ⟨hx0, hxa⟩
        exact ⟨⟨hx0, (le_of_lt hxa).trans haL⟩, hxa⟩
    rw [hfun, setIntegral_indicator measurableSet_Iio, hinter, setIntegral_const,
      measureReal_def, Real.volume_Ioo, ENNReal.toReal_ofReal (sub_nonneg.mpr ha0.le)]
    simp only [sub_zero, smul_eq_mul, mul_one, dif_pos hA]
    rfl
  · have hempty : A = ∅ := Finset.not_nonempty_iff_eq_empty.mp hA
    subst A
    simp [measureReal_def, Real.volume_Ioc, ENNReal.toReal_ofReal hL]


open Classical in
/-- The left gap and all right gap integrals sum to the interval length. -/
theorem sum_integral_hammersleyGaps (A : Finset ℝ) (L : ℝ) (hL : 0 ≤ L)
    (hbound : ∀ z ∈ A, 0 < z ∧ z ≤ L) :
    (∑ x ∈ A, ∫ y in Ioc x L,
      if ∀ z ∈ A, x < z → y ≤ z then (1 : ℝ) else 0) +
      (∫ x in Ioc 0 L, if ∀ z ∈ A, x < z then (1 : ℝ) else 0) = L := by
  have heq : (∑ x ∈ A, ∫ y in Ioc x L,
      if ∀ z ∈ A, x < z → y ≤ z then (1 : ℝ) else 0) =
      ∑ x ∈ A, hammersleyRightGap A x L := by
    apply Finset.sum_congr rfl
    intro x hx
    exact integral_hammersleyRightGap A x L (hbound x hx).2 (fun z hz => (hbound z hz).2)
  rw [heq, integral_hammersleyLeftGap A L hL hbound]
  exact sum_hammersleyRightGap_add_left A L

end ParetoPeeling
