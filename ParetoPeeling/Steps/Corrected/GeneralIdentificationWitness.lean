import ParetoPeeling.Statements.Thm11General
import ParetoPeeling.Proofs.Sec2.Durier

/-! # Finite witnesses from convex positive superlevels -/

open Set

namespace ParetoPeeling

/-- Convexity of positive superlevels implies the finite-witness property for
any nonnegative function, because a finite Pareto hull lies in its convex hull. -/
theorem hasFiniteWitnessProperty_of_convex_positive_superlevels
    (φ : PlanarNorm) (b : Plane → ℝ) (hb : ∀ x, 0 ≤ b x)
    (hconv : ∀ t : ℝ, 0 < t → Convex ℝ {x | t ≤ b x}) :
    HasFiniteWitnessProperty φ b := by
  intro F hF x hx
  obtain ⟨z, hz, hmin⟩ := F.exists_min_image b hF
  refine ⟨z, hz, ?_⟩
  by_contra hn
  have hlt : b x < b z := lt_of_not_ge hn
  have hpos : 0 < b z := lt_of_le_of_lt (hb x) hlt
  have hsub : (F : Set Plane) ⊆ {y | b z ≤ b y} := by
    intro y hy
    exact hmin y hy
  have hxconv : x ∈ convexHull ℝ (F : Set Plane) :=
    Durier.paretoHull_subset_convexHull φ F.finite_toSet.isCompact (interior_subset hx)
  have hxlevel := convexHull_min hsub (hconv (b z) hpos) hxconv
  exact (not_le_of_gt hlt) hxlevel

end ParetoPeeling
