import ParetoPeeling.Steps.Corrected.ConstantConvexSimplexBound
import ParetoPeeling.Steps.Corrected.ConstantConvexMovingChain

/-! # Supporting-line height estimates for constant density -/

open MeasureTheory Filter Set
open scoped ENNReal Pointwise InnerProductSpace

namespace ParetoPeeling

universe u

/-- Simultaneously for every corner and support simplex, the same simplex
bounds asymptotic heights at all eventually contained sequences of vertices. -/
theorem ae_constant_moving_height_support_bound (hI : LongestChainBoxInput)
    (φ : PlanarNorm) (U : Set Plane) (f : Plane → ℝ) (hU : IsOpen U)
    (hUb : Bornology.IsBounded U) (hf : IsAdmissibleDensity U f)
    (c : ℝ) (hc : 0 < c) (hconst : ∀ x ∈ U, f x = c)
    (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → Set Plane)
    (hX : ∀ n, IsPoissonPointProcess P (X n)
      (poissonIntensity U fun x => (n : ℝ) * f x)) :
    ∀ᵐ ω ∂P, ∀ p ∈ φ.cornerSet, ∀ ξ x : Plane, ∀ y : ℕ → Plane,
      0 < ⟪ξ, φ.flatW p⟫_ℝ → 0 < ⟪ξ, φ.flatV p⟫_ℝ →
      0 < constantConvexSupport (closure U) ξ - ⟪ξ, x⟫_ℝ →
      (∀ᶠ n in atTop, y n ∈ x +ᵥ φ.flatCone p) →
      limsup (fun n : ℕ => (height φ (X n ω) (y n) : ℝ≥0∞) /
          (n : ℝ≥0∞) ^ (1 / 2 : ℝ)) atTop ≤
        (ENNReal.ofReal (cross (φ.flatW (-p)) (φ.flatV (-p)) * c) /
          ENNReal.ofReal
            ((⟪ξ, φ.flatW p⟫_ℝ / (constantConvexSupport (closure U) ξ - ⟪ξ, x⟫_ℝ)) *
             (⟪ξ, φ.flatV p⟫_ℝ / (constantConvexSupport (closure U) ξ - ⟪ξ, x⟫_ℝ)))) ^
          (1 / 2 : ℝ) := by
  have hs := ae_constant_flatCone_simplex_bound hI φ U f hU hf c hc hconst Ω P X hX
  have hsub : ∀ᵐ ω ∂P, ∀ n, X n ω ⊆ U := ae_all_iff.2 fun n =>
    ((hX n).ae_inter_eq_empty_of_measure_eq_zero hU.measurableSet.compl (by
      rw [poissonIntensity_apply _ _ hU.measurableSet.compl, compl_inter_self]
      simp)).mono fun ω hω => by rwa [← sdiff_eq, sdiff_eq_empty] at hω
  have hfin : ∀ᵐ ω ∂P, ∀ n, (X n ω).Finite := ae_all_iff.2 fun n =>
    ((hX n).ae_finite_inter MeasurableSet.univ (hf.poissonIntensity_lt_top hUb n univ)).mono
      fun ω hω => by rwa [inter_univ] at hω
  filter_upwards [hs, hsub, hfin] with ω hs hsub hfin
  intro p hp ξ x y ha hb hd hy
  let v := pt (⟪ξ, φ.flatW p⟫_ℝ / (constantConvexSupport (closure U) ξ - ⟪ξ, x⟫_ℝ))
    (⟪ξ, φ.flatV p⟫_ℝ / (constantConvexSupport (closure U) ξ - ⟪ξ, x⟫_ℝ))
  have hv0 : 0 < v 0 := by simpa [v] using div_pos ha hd
  have hv1 : 0 < v 1 := by simpa [v] using div_pos hb hd
  have hnp : -p ∈ φ.cornerSet := PlanarNorm.neg_mem_cornerSet_iff.mpr hp
  have hbound := hs (-p) hnp v hv0 hv1 (qLinearMap (φ.flatW (-p)) (φ.flatV (-p)) x)
  have hpoint : ∀ᶠ n : ℕ in atTop, (height φ (X n ω) (y n) : ℝ≥0∞) /
      (n : ℝ≥0∞) ^ (1 / 2 : ℝ) ≤
      (longestChain ((qLinearMap (φ.flatW (-p)) (φ.flatV (-p)) x +ᵥ
        ndsSimplex v) ∩ (qLinearMap (φ.flatW (-p)) (φ.flatV (-p)) '' X n ω)) : ℝ≥0∞) /
        (n : ℝ≥0∞) ^ (1 / 2 : ℝ) := by
    filter_upwards [hy] with n hyn
    apply ENNReal.div_le_div_right
    apply ENat.toENNReal_le.2
    exact height_le_common_support_simplex_chain hp hUb.isCompact_closure (hfin n)
      (fun z hz => subset_closure (hsub n hz)) ξ x (y n) hyn hd
  exact (Filter.limsup_le_limsup hpoint).trans (by
    simpa [v] using hbound)

end ParetoPeeling
