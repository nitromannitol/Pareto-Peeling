import ParetoPeeling.Steps.Corrected.ConstantConvexLimitBound
import ParetoPeeling.Steps.Corrected.ConstantConvexHamiltonian

/-! # Covector bounds for constant-density peeling -/

open MeasureTheory Filter Set
open scoped ENNReal Pointwise InnerProductSpace Topology

namespace ParetoPeeling

universe u

/-- Every positive-Hamiltonian covector supplies an almost-sure upper bound
for rescaled heights along all sequences converging to the domain closure. -/
theorem ae_constant_convergent_height_covector_bound (hI : LongestChainBoxInput)
    (φ : PlanarNorm) (U : Set Plane) (f : Plane → ℝ) (hU : IsOpen U)
    (hUb : Bornology.IsBounded U) (hf : IsAdmissibleDensity U f)
    (c : ℝ) (hc : 0 < c) (hconst : ∀ x ∈ U, f x = c)
    (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → Set Plane)
    (hX : ∀ n, IsPoissonPointProcess P (X n)
      (poissonIntensity U fun x => (n : ℝ) * f x)) :
    ∀ᵐ ω ∂P, ∀ ξ : Plane, 0 < φ.effHamiltonian ξ → ∀ x ∈ closure U,
      ∀ y : ℕ → Plane, Tendsto y atTop (𝓝 x) →
      limsup (fun n : ℕ => (height φ (X n ω) (y n) : ℝ≥0∞) /
          (n : ℝ≥0∞) ^ (1 / 2 : ℝ)) atTop ≤
        ENNReal.ofReal (Real.sqrt c *
          ((constantConvexSupport (closure U) ξ - ⟪ξ, x⟫_ℝ) /
            Real.sqrt (φ.effHamiltonian ξ))) := by
  filter_upwards [ae_constant_convergent_height_bound hI φ U f hU hUb hf c hc hconst Ω P X hX]
    with ω hω
  intro ξ hξ x hx y hy
  obtain ⟨p, hp, ha, hb, hH⟩ := exists_positive_corner_attaining_hamiltonian φ hξ
  have hd := sub_nonneg.mpr (inner_le_constantConvexSupport hUb.isCompact_closure ξ hx)
  have h := hω p hp ξ x y ha hb hd hy
  have hcross : cross (φ.flatW (-p)) (φ.flatV (-p)) = cross (φ.flatW p) (φ.flatV p) := by
    obtain ⟨hw, hv⟩ := PlanarNorm.flatW_neg_and_flatV_neg (φ := φ) p
    rw [hw, hv, cross_neg_left, cross_neg_right, neg_neg]
  rw [hcross] at h
  have hj : 0 < cross (φ.flatW p) (φ.flatV p) := (φ.isFlatConeBasis_flatW_flatV hp).2.2.1
  have heq : cross (φ.flatW p) (φ.flatV p) * c /
      (⟪ξ, φ.flatW p⟫_ℝ * ⟪ξ, φ.flatV p⟫_ℝ) = c / φ.effHamiltonian ξ := by
    rw [hH]
    field_simp
  rw [heq, Real.sqrt_div hc.le] at h
  convert h using 1
  ring

end ParetoPeeling
