import ParetoPeeling.Steps.Thm81.ConeHamiltonianHomogeneity
import ParetoPeeling.Steps.Thm81.ComparisonSteps

/-! Reduction of cone-boundary vanishing to the boundary shape estimate. -/

open Set
open scoped InnerProductSpace

namespace ParetoPeeling.HigherDim

/-- The small-ratio estimate at dual boundary points implies the boundary
vanishing property used in viscosity comparison. -/
theorem coneBoundaryVanishing_of_small_ratios {d : ℕ}
    (g : (Fin d × Bool) → Space d → ℝ) (hg : HasNormalizedConeShapes g)
    (hsmall : ∀ (ks : Fin d × Bool) (p q : Space d),
      p ∈ dualCone (linfCone ks.1 ks.2) → q ∈ linfCone ks.1 ks.2 → q ≠ 0 →
      ⟪p, q⟫_ℝ = 0 → ∀ ε : ℝ, 0 < ε →
        ∃ z ∈ interior (linfCone ks.1 ks.2), ⟪p, z⟫_ℝ / g ks z < ε) :
    ConeBoundaryVanishing g := by
  intro ks p hp q hq hq0
  have hdual : p ∈ dualCone (linfCone ks.1 ks.2) := by
    by_contra h
    have hz : coneHamiltonian (linfCone ks.1 ks.2) (g ks) p = 0 := by
      simp [coneHamiltonian, h]
    linarith
  have hnonneg : 0 ≤ ⟪p, q⟫_ℝ := hdual q hq
  by_contra h
  have hz : ⟪p, q⟫_ℝ = 0 := le_antisymm (not_lt.mp h) hnonneg
  have hc := coneHamiltonian_eq_zero_of_ratio_small _ _ p hdual (hg ks).2.2.1
    (hsmall ks p q hdual hq hq0 hz)
  linarith

end ParetoPeeling.HigherDim
