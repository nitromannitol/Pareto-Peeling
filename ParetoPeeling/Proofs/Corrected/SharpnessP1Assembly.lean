import ParetoPeeling.Steps.Corrected.SharpnessP1Transport
import ParetoPeeling.Steps.Corrected.SharpnessP1Geometry

/-! # Reduction of the constant-density sharpness theorem -/

open Set Filter MeasureTheory

namespace ParetoPeeling

universe u

/-- Theorem L follows from its normalized local Poisson scaling limit. -/
theorem sharpnessP1_L_of_normalized_limit
    (hlocal : ∀ (ψ : PlanarNorm) (p : Plane) (R D : ℝ),
      p ∈ ψ.cornerSet →
      interior (ψ.flatCone p) = {z : Plane | 0 < z 0 ∧ 0 < z 1} →
      interior (ψ.facetCone p) = {z : Plane | z 0 < 0 ∧ 0 < z 1} →
      2 < R → 8 * (R + 1) < D →
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (X : ℕ → Ω → Set Plane),
      (∀ n, IsPoissonPointProcess P (X n)
        (poissonIntensity (sharpnessOrderHull (sharpnessSource R D)) fun _ => (n : ℝ))) →
      ∀ᵐ ω ∂P, ∀ K : Set Plane, IsCompact K →
        K ⊆ Metric.ball (0 : Plane) (1 / 4 : ℝ) →
        TendstoUniformlyOn (fun n => rescaledHeight ψ n (X n ω))
          (sharpnessLocalProfile R) atTop K) : Thm11SharpnessLStmt.{u} := by
  intro φ hφ
  obtain ⟨p, M, R, D, hp, hdet, hR, hD, ⟨a, b, ha, hb, hM0, hM1⟩,
    ho, hbdd, hc, hnc, he, hcompat, hball, hnot, htest⟩ :=
      sharpnessP1_domain_of_two_pairs φ hφ
  refine ⟨M '' sharpnessOrderHull (sharpnessSource R D), M, R, hR, hdet,
    ho, hbdd, hc, hnc, he, hcompat, hball, hnot, htest, ?_⟩
  intro Ω _ P _ X hX
  obtain ⟨p', hp', hf, hq⟩ := sharpness_normalForm_of_scaled_axes φ M hp ha hb hM0 hM1
  have hflat : interior ((φ.compLinearEquiv M).flatCone p') =
      {z : Plane | 0 < z 0 ∧ 0 < z 1} := by
    rw [hf]; exact interior_nonnegQuadrant
  have hfacet : interior ((φ.compLinearEquiv M).facetCone p') =
      {z : Plane | z 0 < 0 ∧ 0 < z 1} := by
    rw [hq, sharpness_interior_upperLeftQuadrant]
  have hb' := sharpnessOrderHull_isBounded _ (sharpnessSource_isBounded hR hD)
  apply sharpnessP1_transport_poisson_limit φ M hdet (sharpnessOrderHull_isOpen _) hb'
    (sharpnessLocalProfile R) P X hX
  intro Y hY
  exact hlocal (φ.compLinearEquiv M) p' R D hp' hflat hfacet hR hD Ω P Y hY

end ParetoPeeling
