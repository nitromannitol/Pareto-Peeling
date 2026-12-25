import ParetoPeeling.Steps.Sec3.HammersleyRestriction
import Mathlib.Data.Set.Finite.Basic

/-! # Hammersley evolutions on a half-line

Finite lists of updates act consistently on particle sets that are finite to
the left of each cutoff. The resulting evolution is independent of the cutoff.
-/

namespace ParetoPeeling

/-- Particles are locally finite to the left when every left ray contains
only finitely many particles. -/
def HammersleyLeftFinite {α : Type} [LinearOrder α] (A : Set α) : Prop :=
  ∀ r, (A ∩ Set.Iic r).Finite

/-- A finite approximation of a half-line evolution at the given cutoff. -/
noncomputable def hammersleyTruncatedEvolve {α : Type} [LinearOrder α]
    (A : Set α) (hA : HammersleyLeftFinite A) (points : List α) (r : α) : Finset α := by
  classical
  exact hammersleyEvolve (hA r).toFinset (points.filter (fun x => decide (x ≤ r)))

/-- Truncations are consistent when the larger cutoff is restricted to the
smaller one. -/
theorem hammersleyTruncatedEvolve_filter_le {α : Type} [LinearOrder α]
    (A : Set α) (hA : HammersleyLeftFinite A) (points : List α) {r s : α} (hrs : r ≤ s) :
    (hammersleyTruncatedEvolve A hA points s).filter (fun x => x ≤ r) =
      hammersleyTruncatedEvolve A hA points r := by
  classical
  unfold hammersleyTruncatedEvolve
  rw [hammersleyEvolve_filter_le]
  have hinit : ((hA s).toFinset.filter (fun x => x ≤ r)) = (hA r).toFinset := by
    ext x
    simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_inter_iff, Set.mem_Iic]
    constructor
    · rintro ⟨⟨hx, _⟩, hxr⟩
      exact ⟨hx, hxr⟩
    · rintro ⟨hx, hxr⟩
      exact ⟨⟨hx, hxr.trans hrs⟩, hxr⟩
  rw [hinit, List.filter_filter]
  congr 1
  apply List.filter_congr
  intro x hx
  by_cases hxr : x ≤ r
  · simp [hxr, hxr.trans hrs]
  · simp [hxr]

/-- If every initial particle and update is at most a cutoff, every particle
of the finite evolution is at most that cutoff. -/
theorem hammersleyEvolve_le_of_bound {α : Type} [LinearOrder α]
    (A : Finset α) (points : List α) (r : α)
    (hA : ∀ x ∈ A, x ≤ r) (hp : ∀ x ∈ points, x ≤ r) :
    ∀ x ∈ hammersleyEvolve A points, x ≤ r := by
  classical
  induction points generalizing A with
  | nil => exact hA
  | cons x xs ih =>
    have hx : x ≤ r := hp x (by simp)
    have hA' : ∀ y ∈ hammersleyUpdate A x, y ≤ r := by
      intro y hy
      rcases Finset.mem_insert.mp (hammersleyUpdate_subset_insert A x hy) with rfl | hyA
      · exact hx
      · exact hA y hyA
    have hp' : ∀ y ∈ xs, y ≤ r := fun y hy => hp y (List.mem_cons_of_mem x hy)
    exact ih _ hA' hp'

/-- The half-line evolution after finitely many updates. -/
noncomputable def hammersleyHalfLineEvolve {α : Type} [LinearOrder α]
    (A : Set α) (hA : HammersleyLeftFinite A) (points : List α) : Set α :=
  {x | x ∈ hammersleyTruncatedEvolve A hA points x}

/-- On each left ray, the half-line evolution is exactly the finite
truncated evolution on that ray. -/
theorem hammersleyHalfLineEvolve_inter_Iic {α : Type} [LinearOrder α]
    (A : Set α) (hA : HammersleyLeftFinite A) (points : List α) (r : α) :
    hammersleyHalfLineEvolve A hA points ∩ Set.Iic r =
      (hammersleyTruncatedEvolve A hA points r : Set α) := by
  classical
  ext x
  simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_setOf_eq, hammersleyHalfLineEvolve,
    Finset.mem_coe]
  constructor
  · rintro ⟨hx, hxr⟩
    have h := hammersleyTruncatedEvolve_filter_le A hA points hxr
    have hx' : x ∈ (hammersleyTruncatedEvolve A hA points r).filter (fun y => y ≤ x) := by
      rw [h]
      exact hx
    exact (Finset.mem_filter.mp hx').1
  · intro hx
    have hbound : x ≤ r := by
      have hm : x ∈ hammersleyEvolve (hA r).toFinset
          (points.filter (fun y => decide (y ≤ r))) := hx
      apply hammersleyEvolve_le_of_bound (hA r).toFinset
        (points.filter (fun y => decide (y ≤ r))) r _ _ x hm
      · intro y hy
        have hy' : y ∈ A ∩ Set.Iic r := by simpa using hy
        exact hy'.2
      · intro y hy
        exact of_decide_eq_true (List.mem_filter.mp hy).2
    have h := hammersleyTruncatedEvolve_filter_le A hA points hbound
    refine ⟨?_, hbound⟩
    rw [← h]
    exact Finset.mem_filter.mpr ⟨hx, le_rfl⟩

/-- Finite updates preserve left local finiteness. -/
theorem hammersleyHalfLineEvolve_leftFinite {α : Type} [LinearOrder α]
    (A : Set α) (hA : HammersleyLeftFinite A) (points : List α) :
    HammersleyLeftFinite (hammersleyHalfLineEvolve A hA points) := by
  intro r
  rw [hammersleyHalfLineEvolve_inter_Iic]
  exact (hammersleyTruncatedEvolve A hA points r).finite_toSet

/-- The empty update list leaves the particle set unchanged. -/
theorem hammersleyHalfLineEvolve_nil {α : Type} [LinearOrder α]
    (A : Set α) (hA : HammersleyLeftFinite A) :
    hammersleyHalfLineEvolve A hA [] = A := by
  classical
  ext x
  simp [hammersleyHalfLineEvolve, hammersleyTruncatedEvolve, hammersleyEvolve]

/-- Successive finite lists of updates compose to give the evolution for
their concatenation. -/
theorem hammersleyHalfLineEvolve_append {α : Type} [LinearOrder α]
    (A : Set α) (hA : HammersleyLeftFinite A) (xs ys : List α) :
    hammersleyHalfLineEvolve (hammersleyHalfLineEvolve A hA xs)
        (hammersleyHalfLineEvolve_leftFinite A hA xs) ys =
      hammersleyHalfLineEvolve A hA (xs ++ ys) := by
  classical
  ext x
  change x ∈ hammersleyTruncatedEvolve (hammersleyHalfLineEvolve A hA xs)
      (hammersleyHalfLineEvolve_leftFinite A hA xs) ys x ↔
    x ∈ hammersleyTruncatedEvolve A hA (xs ++ ys) x
  have hinit : (hammersleyHalfLineEvolve_leftFinite A hA xs x).toFinset =
      hammersleyTruncatedEvolve A hA xs x := by
    apply Finset.coe_injective
    simpa only [Set.Finite.coe_toFinset] using hammersleyHalfLineEvolve_inter_Iic A hA xs x
  simp only [hammersleyTruncatedEvolve, hinit, List.filter_append, hammersleyEvolve,
    List.foldl_append]

end ParetoPeeling
