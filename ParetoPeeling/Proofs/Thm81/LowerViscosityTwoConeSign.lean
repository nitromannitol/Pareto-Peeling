import ParetoPeeling.Steps.Thm81.ActiveConeClassification

/-! # Sign analysis of two active signed cones (the two-active-cone case)

For two signed cones `(k, s)` and `(j, t)` with `k ≠ j` that are both active at a vector `p`, the
coordinates of `p` off `{k, j}` vanish, `|p k| = |p j|`, and the signs are fixed by `s` and `t`.
For `s ≠ t` this gives `p k + p j = 0`, and for `s = t` it gives `p k = p j`. For `k = j` and
`s ≠ t` both cones active force `p = 0`. -/

open Set Finset
open scoped InnerProductSpace

namespace ParetoPeeling.HigherDim

lemma signedCoord_not_eq_neg {d : ℕ} (k : Fin d) (s : Bool) (x : Space d) :
    signedCoord k (!s) x = -signedCoord k s x := by
  cases s <;> simp [signedCoord]

lemma neg_abs_le_signedCoord {d : ℕ} (k : Fin d) (s : Bool) (x : Space d) :
    -|x k| ≤ signedCoord k s x := by
  unfold signedCoord
  split_ifs
  · exact neg_abs_le _
  · linarith [le_abs_self (x k)]

theorem two_active_abs_eq {d : ℕ} {k j : Fin d} (hjk : j ≠ k) {s t : Bool} {p : Space d}
    (hk : ∀ q ∈ linfCone k s, ⟪p, q⟫_ℝ ≤ 0) (hj : ∀ q ∈ linfCone j t, ⟪p, q⟫_ℝ ≤ 0) :
    |p k| = |p j| ∧ (∀ l, l ≠ k → l ≠ j → p l = 0) ∧
      signedCoord k s p = -|p k| ∧ signedCoord j t p = -|p j| := by
  have hk' := (active_cone_iff_coordinate_sum k s p).1 hk
  have hj' := (active_cone_iff_coordinate_sum j t p).1 hj
  have hjmem : j ∈ Finset.univ.erase k := Finset.mem_erase.2 ⟨hjk, Finset.mem_univ j⟩
  have hkmem : k ∈ Finset.univ.erase j := Finset.mem_erase.2 ⟨hjk.symm, Finset.mem_univ k⟩
  have hsplit1 := Finset.add_sum_erase (Finset.univ.erase k) (fun i => |p i|) hjmem
  have hsplit2 := Finset.add_sum_erase (Finset.univ.erase j) (fun i => |p i|) hkmem
  have hR1 : 0 ≤ ∑ i ∈ (Finset.univ.erase k).erase j, |p i| :=
    Finset.sum_nonneg fun i _ => abs_nonneg _
  have hR2 : 0 ≤ ∑ i ∈ (Finset.univ.erase j).erase k, |p i| :=
    Finset.sum_nonneg fun i _ => abs_nonneg _
  have hF1 := neg_abs_le_signedCoord k s p
  have hF2 := neg_abs_le_signedCoord j t p
  simp only at hsplit1 hsplit2
  have hab1 : |p j| + ∑ i ∈ (Finset.univ.erase k).erase j, |p i| ≤ |p k| := by
    linarith
  have hab2 : |p k| + ∑ i ∈ (Finset.univ.erase j).erase k, |p i| ≤ |p j| := by
    linarith
  have hR1z : ∑ i ∈ (Finset.univ.erase k).erase j, |p i| = 0 := by linarith
  have habs : |p k| = |p j| := by linarith
  have hzero : ∀ l, l ≠ k → l ≠ j → p l = 0 := by
    intro l hlk hlj
    have hl : l ∈ (Finset.univ.erase k).erase j :=
      Finset.mem_erase.2 ⟨hlj, Finset.mem_erase.2 ⟨hlk, Finset.mem_univ l⟩⟩
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => abs_nonneg (p i))).1 hR1z l hl
    exact abs_eq_zero.1 this
  have hsk : signedCoord k s p = -|p k| := by linarith
  have hsj : signedCoord j t p = -|p j| := by linarith
  exact ⟨habs, hzero, hsk, hsj⟩

theorem two_active_sign_rel {d : ℕ} {k j : Fin d} (hjk : j ≠ k) {s t : Bool} {p : Space d}
    (hk : ∀ q ∈ linfCone k s, ⟪p, q⟫_ℝ ≤ 0) (hj : ∀ q ∈ linfCone j t, ⟪p, q⟫_ℝ ≤ 0) :
    (s ≠ t → p k + p j = 0) ∧ (s = t → p k = p j) := by
  obtain ⟨habs, _, hsk, hsj⟩ := two_active_abs_eq hjk hk hj
  unfold signedCoord at hsk hsj
  cases s <;> cases t <;> simp at hsk hsj ⊢ <;> linarith

theorem same_index_active_zero {d : ℕ} {k : Fin d} {s : Bool} {p : Space d}
    (hk : ∀ q ∈ linfCone k s, ⟪p, q⟫_ℝ ≤ 0) (hk' : ∀ q ∈ linfCone k (!s), ⟪p, q⟫_ℝ ≤ 0) :
    ∀ l, p l = 0 := by
  have h1 := (active_cone_iff_coordinate_sum k s p).1 hk
  have h2 := (active_cone_iff_coordinate_sum k (!s) p).1 hk'
  rw [signedCoord_not_eq_neg] at h2
  have hS0 : 0 ≤ ∑ i ∈ Finset.univ.erase k, |p i| :=
    Finset.sum_nonneg fun i _ => abs_nonneg _
  have hS : ∑ i ∈ Finset.univ.erase k, |p i| = 0 := by linarith
  have hsig : signedCoord k s p = 0 := by linarith
  intro l
  by_cases hl : l = k
  · subst hl
    unfold signedCoord at hsig
    split_ifs at hsig with hs
    · exact hsig
    · linarith
  · have hl' : l ∈ Finset.univ.erase k := Finset.mem_erase.2 ⟨hl, Finset.mem_univ l⟩
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => abs_nonneg (p i))).1 hS l hl'
    exact abs_eq_zero.1 this

theorem inner_eq_two_coords {d : ℕ} {k j : Fin d} (hjk : j ≠ k) {p : Space d}
    (hp : ∀ l, l ≠ k → l ≠ j → p l = 0) (v : Space d) :
    ⟪p, v⟫_ℝ = p k * v k + p j * v j := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  rw [Fintype.sum_eq_add k j hjk.symm]
  · ring
  · intro l hl
    simp [hp l hl.1 hl.2]

end ParetoPeeling.HigherDim
