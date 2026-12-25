import ParetoPeeling.Defs.NDS
import ParetoPeeling.Infra.ParetoHull

/-! # Height function of Pareto hull peeling versus `Q`-nondominated sorting (Section 4.1)

Support for Proposition 4.1 (`prop:compare_to_nds`) and
Proposition 4.2 (`prop:basic_boundary_condition`).

* `mem_interior_qndsHull_succ_of_sub_mem_interior`: if `a ∈ A ∩ int(S_k^Q(A))` and `x ∈ a + int(Q)`, then
  `x ∈ int(S_{k+1}^Q(A))` (definition of `S_{k+1}^Q(A) = 𝒟^Q(A ∩ int(S_k^Q(A)))`).
* `interior_peel_subset_interior_qndsHull`: if every `x ∈ int(E_{j+1}(A))` lies in `a + int(Q)` for some
  `a ∈ A ∩ int(E_j(A))`, then `int(E_k(A)) ⊆ int(S_k^Q(A))` for every `k` (induction on `k`).
* `height_le_qndsDepth_of_interior_subset`: `int(E_k(A)) ⊆ int(S_k^Q(A))` for all `k ≥ 1` gives `u_A ≤ s_A^Q`.
* `height_eq_zero_of_subset_of_not_mem_interior`: if `A ⊆ B` and `x ∉ int(𝒫(B))`, then `u_A(x) = 0`
  (monotonicity of the Pareto hull, eq. `eq:monotonicity`).
-/

open scoped Pointwise

namespace ParetoPeeling

variable {φ : PlanarNorm} {Q A : Set Plane}

@[simp] lemma qndsHull_zero (Q A : Set Plane) : qndsHull Q A 0 = Set.univ := rfl

lemma qndsHull_succ (Q A : Set Plane) (k : ℕ) :
    qndsHull Q A (k + 1) = coneDominated Q (A ∩ interior (qndsHull Q A k)) := rfl

/-- If `a ∈ A ∩ int(S_k^Q(A))` and `x - a ∈ int(Q)`, then `x ∈ int(S_{k+1}^Q(A))`: the open set `a + int(Q)`
consists of points `Q`-dominated by `a`. -/
lemma mem_interior_qndsHull_succ_of_sub_mem_interior {k : ℕ} {a x : Plane} (ha : a ∈ A)
    (hak : a ∈ interior (qndsHull Q A k)) (hxa : x - a ∈ interior Q) :
    x ∈ interior (qndsHull Q A (k + 1)) := by
  have hsub : a +ᵥ interior Q ⊆ qndsHull Q A (k + 1) := by
    intro z hz
    rw [qndsHull_succ, coneDominated, Set.mem_iUnion₂]
    exact ⟨a, ⟨ha, hak⟩, (interior_subset (mem_vadd_set_iff_sub_mem.mp hz) : z - a ∈ Q)⟩
  exact interior_maximal hsub (isOpen_interior.vadd a) (mem_vadd_set_iff_sub_mem.mpr hxa)

/-- **Comparison of the hulls**: if every `x ∈ int(E_{j+1}(A))` lies in `a + int(Q)` for some
`a ∈ A ∩ int(E_j(A))`, then `int(E_k(A)) ⊆ int(S_k^Q(A))` for every `k` (induction on `k`; for `k = 0` both
sides are `ℝ²` by the index conventions of `peel` and `qndsHull`). -/
lemma interior_peel_subset_interior_qndsHull
    (hcov : ∀ (j : ℕ) (x : Plane), x ∈ interior (peel φ A (j + 1)) →
      ∃ a ∈ A ∩ interior (peel φ A j), x - a ∈ interior Q) :
    ∀ k : ℕ, interior (peel φ A k) ⊆ interior (qndsHull Q A k)
  | 0 => by simp
  | k + 1 => by
    intro x hx
    obtain ⟨a, ⟨ha, hak⟩, hxa⟩ := hcov k x hx
    exact mem_interior_qndsHull_succ_of_sub_mem_interior ha
      (interior_peel_subset_interior_qndsHull hcov k hak) hxa

/-- If `int(E_k(A)) ⊆ int(S_k^Q(A))` for every `k ≥ 1`, then `u_A ≤ s_A^Q` (both are the number of indices
`k ≥ 1` whose interior contains the point, paper eq. `eq:height`). -/
lemma height_le_qndsDepth_of_interior_subset
    (h : ∀ k : ℕ, 1 ≤ k → interior (peel φ A k) ⊆ interior (qndsHull Q A k)) (x : Plane) :
    height φ A x ≤ qndsDepth Q A x :=
  Set.encard_le_encard fun k hk => ⟨hk.1, h k hk.1 hk.2⟩

/-- If `A ⊆ B` and `x ∉ int(𝒫(B))`, then `u_A(x) = 0`: by monotonicity of the Pareto hull (eq. `eq:monotonicity`),
`int(E_1(A)) = int(𝒫(A)) ⊆ int(𝒫(B))`, and `u_A` vanishes off `int(E_1(A))`. -/
lemma height_eq_zero_of_subset_of_not_mem_interior {A B : Set Plane} (hAB : A ⊆ B) {x : Plane}
    (hx : x ∉ interior (paretoHull φ B)) : height φ A x = 0 :=
  height_eq_zero_of_not_mem_interior fun h => hx (interior_mono (paretoHull_mono φ hAB) h)

end ParetoPeeling
