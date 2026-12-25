import ParetoPeeling.Statements.Thm81Replacement

/-! # Theorem 8.1 comparison: deterministic basics

* A function with `H (t • p) = t ^ d * H p` for `t ≥ 0` vanishes at `0` when `d ≠ 0`.
* Every member of the finite-witness class `S_U` is strictly positive on `U`: a zero
  there is a zero lower contact, which forces `1 ≤ H 0 = 0`.

Both are deterministic consequences of the definitions in `Statements/Thm81Replacement.lean`
(the lower viscosity lemma, positivity; the cone Hamiltonian lemma). -/

open Filter Set

namespace ParetoPeeling.HigherDim

/-- A function with `H (t • p) = t ^ d * H p` for `t ≥ 0` vanishes at `0` when `d ≠ 0`. -/
theorem hamiltonian_zero_of_homogeneous {d : ℕ} (hd : d ≠ 0) {H : Space d → ℝ}
    (hhom : ∀ t : ℝ, 0 ≤ t → ∀ p : Space d, H (t • p) = t ^ d * H p) : H 0 = 0 := by
  have h := hhom 0 le_rfl 0
  rw [zero_smul, zero_pow hd, zero_mul] at h
  exact h

/-- The Hamiltonian properties give `H 0 = 0` in every positive dimension. -/
theorem hasHamiltonianProperties_zero {d : ℕ} (hd : d ≠ 0) {H : Space d → ℝ}
    (hH : HasHamiltonianProperties H) : H 0 = 0 :=
  hamiltonian_zero_of_homogeneous hd fun t ht p => hH.2.2.2 t ht p

/-- Every member of the finite-witness class is strictly positive on `U` when `H 0 = 0`. -/
theorem isPeelingSupersolution_pos {d : ℕ} {H : Space d → ℝ} (hH0 : H 0 = 0)
    {U : Set (Space d)} {b : Space d → ℝ} (hb : IsPeelingSupersolution H U b)
    {x : Space d} (hx : x ∈ U) : 0 < b x := by
  obtain ⟨_, hnonneg, _, _, hsuper, _⟩ := hb
  refine lt_of_le_of_ne (hnonneg x) fun hzero => ?_
  have hψ : IsSmoothTestFunctionAt (fun _ : Space d => (0 : ℝ)) x :=
    ⟨univ, univ_mem, contDiffOn_const⟩
  have htouch : ∃ r > 0, (∀ y ∈ Metric.closedBall x r, (fun _ : Space d => (0 : ℝ)) y ≤ b y) ∧
      (fun _ : Space d => (0 : ℝ)) x = b x :=
    ⟨1, one_pos, fun y _ => hnonneg y, hzero⟩
  have hgrad : gradient (fun _ : Space d => (0 : ℝ)) x = 0 := by
    simp [gradient]
  have h := hsuper.2 x hx _ hψ htouch
  rw [hgrad, hH0] at h
  norm_num at h

end ParetoPeeling.HigherDim
