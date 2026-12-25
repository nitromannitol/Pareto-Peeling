import ParetoPeeling.Statements.Thm81Replacement

/-! # Theorem 8.1 comparison core: cone Hamiltonians

* `compCore_coneHamiltonian_nonneg`: a cone Hamiltonian is nonnegative when the shape is positive
  on the interior of the cone (each ratio `⟪p, q⟫ / g q` is nonnegative on the dual cone).
* `compCore_exists_cone_of_chain_gt_one`: `1 < chainHamiltonian g p` selects a signed cone with
  `1 < coneHamiltonian (linfCone ks) (g ks) p ^ d`.
* `compCore_one_lt_of_pow_gt_one`: a nonnegative `c` with `1 < c ^ n` satisfies `1 < c`. -/

open Set
open scoped InnerProductSpace

namespace ParetoPeeling.HigherDim

variable {d : ℕ}

theorem compCore_coneHamiltonian_nonneg {K : Set (Space d)} {g : Space d → ℝ}
    (hg : ∀ q ∈ interior K, 0 < g q) (p : Space d) : 0 ≤ coneHamiltonian K g p := by
  unfold coneHamiltonian
  split_ifs with hp
  · apply Real.sInf_nonneg
    rintro r ⟨q, hq, rfl⟩
    exact div_nonneg (hp q (interior_subset hq)) (hg q hq).le
  · exact le_rfl

theorem compCore_exists_cone_of_chain_gt_one (g : (Fin d × Bool) → Space d → ℝ) {p : Space d}
    (h : 1 < chainHamiltonian g p) :
    ∃ ks : Fin d × Bool, 1 < coneHamiltonian (linfCone ks.1 ks.2) (g ks) p ^ d := by
  by_contra hcon
  have hle : chainHamiltonian g p ≤ 1 := by
    unfold chainHamiltonian
    apply Real.sSup_le
    · rintro _ ⟨ks, rfl⟩
      exact not_lt.mp fun hk => hcon ⟨ks, hk⟩
    · norm_num
  linarith

theorem compCore_one_lt_of_pow_gt_one {c : ℝ} (hc : 0 ≤ c) {n : ℕ} (h : 1 < c ^ n) : 1 < c := by
  by_contra hcon
  exact absurd h (not_lt.mpr (pow_le_one₀ hc (not_lt.mp hcon)))

end ParetoPeeling.HigherDim
