import ParetoPeeling.Steps.Sec3.HammersleyMoveInsertion

/-! # Gaps between Hammersley particles

The successive gaps of a finite configuration telescope to the distance
between its leftmost particle and a fixed right endpoint.
-/

namespace ParetoPeeling

/-- Distance from a point to its nearest right neighbor, or the endpoint. -/
noncomputable def hammersleyRightGap (A : Finset ℝ) (x L : ℝ) : ℝ := by
  classical
  let R := A.filter (fun y => x < y)
  exact if h : R.Nonempty then R.min' h - x else L - x

/-- The sum of successive right gaps telescopes from the leftmost point. -/
theorem sum_hammersleyRightGap (A : Finset ℝ) (L : ℝ) (hA : A.Nonempty) :
    (∑ x ∈ A, hammersleyRightGap A x L) = L - A.min' hA := by
  classical
  induction hn : A.card using Nat.strong_induction_on generalizing A with
  | h n ih =>
    let m := A.min' hA
    let B := A.erase m
    have hm : m ∈ A := Finset.min'_mem A hA
    have hmin (x : ℝ) (hx : x ∈ A) : m ≤ x := Finset.min'_le A x hx
    have hfilter_m : A.filter (fun z => m < z) = B := by
      ext z
      simp only [Finset.mem_filter, B, Finset.mem_erase]
      constructor
      · rintro ⟨hz, hmz⟩
        exact ⟨ne_of_gt hmz, hz⟩
      · rintro ⟨hzm, hz⟩
        exact ⟨hz, lt_of_le_of_ne (hmin z hz) (Ne.symm hzm)⟩
    have hfilter (x : ℝ) (hx : x ∈ B) :
        A.filter (fun z => x < z) = B.filter (fun z => x < z) := by
      have hmx : m ≤ x := hmin x (Finset.mem_of_mem_erase hx)
      have hnot : m ∉ A.filter (fun z => x < z) := by
        simp only [Finset.mem_filter, not_and]
        intro _ hxm
        exact (not_lt_of_ge hmx) hxm
      simp [B, Finset.filter_erase, Finset.erase_eq_of_notMem hnot]
    have hgap (x : ℝ) (hx : x ∈ B) : hammersleyRightGap A x L = hammersleyRightGap B x L := by
      unfold hammersleyRightGap
      rw [hfilter x hx]
    have hsplit : (∑ x ∈ A, hammersleyRightGap A x L) =
        (∑ x ∈ B, hammersleyRightGap B x L) + hammersleyRightGap A m L := by
      have h := (Finset.sum_erase_add A (fun x => hammersleyRightGap A x L) hm).symm
      calc
        _ = (∑ x ∈ B, hammersleyRightGap A x L) + hammersleyRightGap A m L := h
        _ = _ := by rw [Finset.sum_congr rfl (fun x hx => hgap x hx)]
    rw [hsplit]
    by_cases hB : B.Nonempty
    · have hBlt : B.card < n := by
        have hp : 0 < A.card := Finset.card_pos.mpr hA
        simp only [B, Finset.card_erase_of_mem hm]
        omega
      have hrec := ih B.card hBlt B hB rfl
      have hgm : hammersleyRightGap A m L = B.min' hB - m := by
        unfold hammersleyRightGap
        rw [hfilter_m]
        simp [hB]
      rw [hrec, hgm]
      dsimp only [m]
      ring
    · have hBempty : B = ∅ := Finset.not_nonempty_iff_eq_empty.mp hB
      have hgm : hammersleyRightGap A m L = L - m := by
        unfold hammersleyRightGap
        rw [hfilter_m]
        simp [hB]
      simp only [hBempty, Finset.sum_empty, zero_add, hgm]
      rfl


open Classical in
/-- Left boundary gap plus all right gaps equals the endpoint. -/
theorem sum_hammersleyRightGap_add_left (A : Finset ℝ) (L : ℝ) :
    (∑ x ∈ A, hammersleyRightGap A x L) +
      (if h : A.Nonempty then A.min' h else L) = L := by
  by_cases hA : A.Nonempty
  · rw [dif_pos hA, sum_hammersleyRightGap A L hA]
    ring
  · have hAempty : A = ∅ := Finset.not_nonempty_iff_eq_empty.mp hA
    simp [hAempty]

end ParetoPeeling
