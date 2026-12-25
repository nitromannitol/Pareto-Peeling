import ParetoPeeling.Steps.Thm81.EfficientBoundary
import ParetoPeeling.Steps.Thm81.OrthantLinear

/-! Thin facets of a signed cone at an efficient-domain boundary. -/

open Set
open scoped Topology

namespace ParetoPeeling.HigherDim

/-- A coordinate facet functional for a signed cone. -/
def coneFacet {d : ℕ} (k j : Fin d) (s b : Bool) (x : Space d) : ℝ :=
  signedCoord k s x + if b then x j else -x j

/-- Every facet functional is nonnegative on the signed cone. -/
theorem coneFacet_nonneg {d : ℕ} (k j : Fin d) (s b : Bool)
    {x : Space d} (hx : x ∈ linfCone k s) : 0 ≤ coneFacet k j s b x := by
  have h := abs_coordinate_le_linfNorm x j
  change signedCoord k s x = linfNorm x at hx
  unfold coneFacet
  rw [hx]
  cases b <;> simp <;> linarith [neg_abs_le (x j), le_abs_self (x j)]

/-- A vector outside the cone violates a facet with a non-axis coordinate. -/
theorem exists_negative_coneFacet {d : ℕ} (k : Fin d) (s : Bool)
    (hother : ∃ j : Fin d, j ≠ k) {x : Space d} (hx : x ∉ linfCone k s) :
    ∃ j : Fin d, j ≠ k ∧ ∃ b : Bool, coneFacet k j s b x < 0 := by
  by_contra h
  push Not at h
  have hσ : 0 ≤ signedCoord k s x := by
    obtain ⟨j, hj⟩ := hother
    have h1 := h j hj true
    have h2 := h j hj false
    simp only [coneFacet, Bool.false_eq_true, ↓reduceIte] at h1 h2
    linarith
  have hcoord : ∀ j : Fin d, |x j| ≤ signedCoord k s x := by
    intro j
    by_cases hj : j = k
    · subst j
      unfold signedCoord at hσ ⊢
      cases s <;> simp only [Bool.false_eq_true, ↓reduceIte] at hσ ⊢
      · rw [abs_of_nonpos (by linarith)]
      · rw [abs_of_nonneg hσ]
    · have h1 := h j hj true
      have h2 := h j hj false
      simp only [coneFacet, Bool.false_eq_true, ↓reduceIte] at h1 h2
      exact abs_le.mpr ⟨by linarith, by linarith⟩
  apply hx
  change signedCoord k s x = linfNorm x
  apply le_antisymm
  · have hh := abs_coordinate_le_linfNorm x k
    unfold signedCoord
    cases s <;> simp <;> linarith [neg_abs_le (x k), le_abs_self (x k)]
  · change ‖WithLp.ofLp x‖ ≤ signedCoord k s x
    apply (pi_norm_le_iff_of_nonneg hσ).2
    intro j
    simpa only [Real.norm_eq_abs] using hcoord j

/-- A point in the cone based at a nearby query, but outside the cone based
at the boundary point, lies in a facet slab of width proportional to the
distance between the two bases. -/
theorem exists_thin_coneFacet {d : ℕ} (k : Fin d) (s : Bool)
    (hother : ∃ j : Fin d, j ≠ k) (x y z : Space d) {r : ℝ}
    (hy : ‖y - x‖ ≤ r) (hz : z - y ∈ linfCone k s)
    (hout : z - x ∉ linfCone k s) :
    ∃ j : Fin d, j ≠ k ∧ ∃ b : Bool,
      -2 * r ≤ coneFacet k j s b (z - x) ∧ coneFacet k j s b (z - x) < 0 := by
  obtain ⟨j, hj, b, hb⟩ := exists_negative_coneFacet k s hother hout
  refine ⟨j, hj, b, ?_, hb⟩
  have hpos := coneFacet_nonneg k j s b hz
  have hnorm1 : |(y - x) k| ≤ r := (PiLp.norm_apply_le (y - x) k).trans hy
  have hnorm2 : |(y - x) j| ≤ r := (PiLp.norm_apply_le (y - x) j).trans hy
  simp only [coneFacet, signedCoord, PiLp.sub_apply] at hpos ⊢
  cases s <;> cases b <;> simp_all <;>
    linarith [abs_le.mp hnorm1, abs_le.mp hnorm2]

/-- All cloud points in a nearby query cone are covered by thin facet slabs
when the reference cone avoids the cloud. -/
theorem local_cone_subset_facetSlabs {d : ℕ} (k : Fin d) (s : Bool)
    (hother : ∃ j : Fin d, j ≠ k) (x y : Space d) {r : ℝ}
    (hy : ‖y - x‖ ≤ r) {A : Set (Space d)}
    (havoid : ∀ z ∈ A, z - x ∉ linfCone k s) :
    {z | z ∈ A ∧ z - y ∈ linfCone k s} ⊆
      ⋃ j : Fin d, ⋃ b : Bool,
        {z | j ≠ k ∧ z ∈ A ∧ -2 * r ≤ coneFacet k j s b (z - x) ∧
          coneFacet k j s b (z - x) < 0} := by
  intro z hz
  obtain ⟨j, hj, b, hlow, hhigh⟩ := exists_thin_coneFacet k s hother x y z hy hz.2 (havoid z hz.1)
  exact mem_iUnion.mpr ⟨j, mem_iUnion.mpr ⟨b, hj, hz.1, hlow, hhigh⟩⟩

/-- An efficient open domain has a cone at each exterior point whose nearby
query cones meet the domain only inside thin facet slabs. -/
theorem exists_boundary_cone_facetSlabs {d : ℕ} {U : Set (Space d)}
    (hU : IsOpen U) (hEff : IsParetoEfficient linfNorm U) (hd : 2 ≤ d)
    {x : Space d} (hx : x ∉ U) :
    ∃ ks : Fin d × Bool, ∀ y : Space d, ∀ r : ℝ, ‖y - x‖ ≤ r →
      {z | z ∈ U ∧ z - y ∈ linfCone ks.1 ks.2} ⊆
        ⋃ j : Fin d, ⋃ b : Bool,
          {z | j ≠ ks.1 ∧ z ∈ U ∧ -2 * r ≤ coneFacet ks.1 j ks.2 b (z - x) ∧
            coneFacet ks.1 j ks.2 b (z - x) < 0} := by
  obtain ⟨ks, hks⟩ := exists_linfCone_avoiding_open_efficient hU hEff hx
  refine ⟨ks, ?_⟩
  intro y r hy
  apply local_cone_subset_facetSlabs ks.1 ks.2 ?_ x y hy hks
  let j : Fin d := if ks.1 = ⟨0, by omega⟩ then ⟨1, by omega⟩ else ⟨0, by omega⟩
  refine ⟨j, ?_⟩
  dsimp [j]
  split_ifs with h <;> simp_all [Fin.ext_iff, eq_comm]

end ParetoPeeling.HigherDim
