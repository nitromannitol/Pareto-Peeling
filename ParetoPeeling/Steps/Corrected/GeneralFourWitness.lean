import ParetoPeeling.Steps.Corrected.GeneralInfWitness
import ParetoPeeling.Proofs.Sec6.ConeReduction
import ParetoPeeling.Proofs.Sec2.Durier

/-! # Four-witness consequences of the finite-witness property -/

open Set
open scoped Pointwise Topology

namespace ParetoPeeling

/-- Four witnesses in the four open cones surrounding a query force one of
their values below the query value. The criterion includes arbitrary additional
facets and curved pieces of the norm ball. -/
theorem HasFiniteWitnessProperty.four_cone_le {φ : PlanarNorm} {b : Plane → ℝ}
    (hb : HasFiniteWitnessProperty φ b) {p x a c d e : Plane} (hp : p ∈ φ.cornerSet)
    (ha : a ∈ x +ᵥ interior (φ.flatCone p))
    (hc : c ∈ x +ᵥ -interior (φ.flatCone p))
    (hd : d ∈ x +ᵥ interior (φ.facetCone p))
    (he : e ∈ x +ᵥ -interior (φ.facetCone p)) :
    b a ≤ b x ∨ b c ≤ b x ∨ b d ≤ b x ∨ b e ≤ b x := by
  classical
  let F : Finset Plane := {a, c, d, e}
  have hF : F.Nonempty := by simp [F]
  have hx : x ∈ interior (paretoHull φ (F : Set Plane)) := by
    apply lemma62ConeConditionStep_of_thm21 thm21 φ (F : Set Plane)
      (Finset.finite_toSet F) x p hp
    refine ⟨a, c, d, e, ⟨ha, ?_⟩, ⟨hc, ?_⟩, ⟨hd, ?_⟩, ⟨he, ?_⟩⟩ <;> simp [F]
  obtain ⟨z, hz, hzx⟩ := hb F hF x hx
  simp only [F, Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz with rfl | rfl | rfl | rfl <;> simp_all

/-- Four points of a strict superlevel cannot surround a lower query in the
four open cones of any flat facet. -/
theorem HasFiniteWitnessProperty.not_four_cone_gt {φ : PlanarNorm} {b : Plane → ℝ}
    (hb : HasFiniteWitnessProperty φ b) {p x a c d e : Plane} (hp : p ∈ φ.cornerSet)
    (ha : a ∈ x +ᵥ interior (φ.flatCone p))
    (hc : c ∈ x +ᵥ -interior (φ.flatCone p))
    (hd : d ∈ x +ᵥ interior (φ.facetCone p))
    (he : e ∈ x +ᵥ -interior (φ.facetCone p))
    (ha' : b x < b a) (hc' : b x < b c) (hd' : b x < b d) (he' : b x < b e) : False := by
  rcases hb.four_cone_le hp ha hc hd he with h | h | h | h <;> linarith

end ParetoPeeling
