import ParetoPeeling.Steps.Corrected.ConstantConvexCompactLevel
import ParetoPeeling.Steps.Corrected.ConstantConvexNormalized
import ParetoPeeling.Proofs.Sec1.Hamiltonian
import ParetoPeeling.Proofs.Sec2.Duality

/-! # Active covectors for the support envelope -/

open Set Metric
open scoped InnerProductSpace

namespace ParetoPeeling

/-- A continuous normalization with a nonempty level set admits a minimizer
of the support gap at each interior-ball point. -/
theorem exists_normalized_support_minimizer {K : Set Plane} (hK : IsCompact K)
    {x : Plane} {r : ℝ} (hr : 0 < r) (hball : closedBall x r ⊆ K)
    (g : Plane → ℝ) (hg : Continuous g) {p₀ : Plane} (hp₀ : g p₀ = 1) :
    ∃ p : Plane, g p = 1 ∧ ∀ q : Plane, g q = 1 →
      constantConvexSupport K p - ⟪p, x⟫_ℝ ≤ constantConvexSupport K q - ⟪q, x⟫_ℝ := by
  let F : Plane → ℝ := fun p => constantConvexSupport K p - ⟪p, x⟫_ℝ
  let S : Set Plane := {p | g p = 1 ∧ F p ≤ F p₀}
  have hcompact : IsCompact S := isCompact_normalized_support_sublevel hK hr hball g hg (F p₀)
  have hF : Continuous F := (constantConvexSupport_continuous hK).sub
    (continuous_id.inner continuous_const)
  obtain ⟨p, hp, hmin⟩ := hcompact.exists_isMinOn ⟨p₀, hp₀, le_rfl⟩ hF.continuousOn
  refine ⟨p, hp.1, ?_⟩
  intro q hq
  change F p ≤ F q
  by_cases hqB : F q ≤ F p₀
  · exact hmin ⟨hq, hqB⟩
  · exact le_trans hp.2 (le_of_not_ge hqB)

/-- At an interior-ball point the envelope is attained by a covector with
unit square-root Hamiltonian. -/
theorem exists_constantConvexEnvelope_minimizer (φ : PlanarNorm)
    (hφ : φ.HasBoundaryFacet) {U : Set Plane} (hUb : Bornology.IsBounded U)
    {x : Plane} {r : ℝ} (hr : 0 < r) (hball : closedBall x r ⊆ closure U) (c : ℝ) :
    ∃ p : Plane, Real.sqrt (φ.effHamiltonian p) = 1 ∧
      constantConvexEnvelope φ U c x = Real.sqrt c *
        (constantConvexSupport (closure U) p - ⟪p, x⟫_ℝ) ∧
      ∀ q : Plane, Real.sqrt (φ.effHamiltonian q) = 1 →
        constantConvexSupport (closure U) p - ⟪p, x⟫_ℝ ≤
          constantConvexSupport (closure U) q - ⟪q, x⟫_ℝ := by
  obtain ⟨p₀, hp₀⟩ := φ.exists_effHamiltonian_pos hφ
  obtain ⟨q₀, hq₀, -⟩ := exists_normalized_support_covector φ (closure U) x p₀ hp₀
  obtain ⟨p, hp, hmin⟩ := exists_normalized_support_minimizer hUb.isCompact_closure hr hball
    (fun q => Real.sqrt (φ.effHamiltonian q)) (Real.continuous_sqrt.comp (prop26 φ).2) hq₀
  refine ⟨p, hp, ?_, hmin⟩
  rw [constantConvexEnvelope_eq_normalized]
  congr 1
  apply IsLeast.csInf_eq
  refine ⟨⟨p, hp, rfl⟩, ?_⟩
  rintro _ ⟨q, hq, rfl⟩
  exact hmin q hq

end ParetoPeeling
