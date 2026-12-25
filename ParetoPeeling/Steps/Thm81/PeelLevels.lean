import ParetoPeeling.Steps.Thm81.ComparisonSteps

/-! Nested peeling and height level sets in arbitrary dimension. -/

open Set
open scoped ENNReal

namespace ParetoPeeling.HigherDim

theorem paretoHull_mono {d : ℕ} (φ : Space d → ℝ) {A B : Set (Space d)}
    (hAB : A ⊆ B) : paretoHull φ A ⊆ paretoHull φ B := by
  intro x hx y hy
  obtain ⟨a, ha, hlt⟩ := hx y hy
  exact ⟨a, hAB ha, hlt⟩

theorem peel_succ_subset {d : ℕ} (φ : Space d → ℝ) (A : Set (Space d)) (k : ℕ) :
    peel φ A (k + 1) ⊆ peel φ A k := by
  induction k with
  | zero => exact Set.subset_univ _
  | succ k ih => exact paretoHull_mono φ (Set.inter_subset_inter_right A (interior_mono ih))

theorem peel_antitone {d : ℕ} (φ : Space d → ℝ) (A : Set (Space d)) : Antitone (peel φ A) :=
  antitone_nat_of_succ_le (peel_succ_subset φ A)

theorem interior_peel_antitone {d : ℕ} (φ : Space d → ℝ) (A : Set (Space d)) :
    Antitone fun k => interior (peel φ A k) :=
  fun _ _ h => interior_mono (peel_antitone φ A h)

/-- Positive height levels are precisely the interiors of the corresponding peels. -/
theorem mem_interior_peel_iff_le_height {d : ℕ} (φ : Space d → ℝ)
    (A : Set (Space d)) (x : Space d) {k : ℕ} (hk : 1 ≤ k) :
    x ∈ interior (peel φ A k) ↔ (k : ℕ∞) ≤ height φ A x := by
  set S : Set ℕ := {k : ℕ | 1 ≤ k ∧ x ∈ interior (peel φ A k)}
  have hdown : ∀ i j, 1 ≤ i → i ≤ j → j ∈ S → i ∈ S :=
    fun i j hi hij hj => ⟨hi, interior_peel_antitone φ A hij hj.2⟩
  have hIcc : ∀ n : ℕ, (Set.Icc 1 n).encard = n := by
    intro n
    rw [← Finset.coe_Icc, Set.encard_coe_eq_coe_finsetCard, Nat.card_Icc, Nat.add_sub_cancel]
  have hIco : ∀ n : ℕ, (Set.Ico 1 n).encard = (n - 1 : ℕ) := by
    intro n
    rw [← Finset.coe_Ico, Set.encard_coe_eq_coe_finsetCard, Nat.card_Ico]
  show x ∈ interior (peel φ A k) ↔ (k : ℕ∞) ≤ S.encard
  constructor
  · intro hx
    rw [← hIcc k]
    exact Set.encard_le_encard fun i hi => hdown i k hi.1 hi.2 ⟨hk, hx⟩
  · intro hle
    by_contra hx
    have hsub : S ⊆ Set.Ico 1 k := by
      intro j hj
      refine ⟨hj.1, lt_of_not_ge fun hkj => hx (hdown k j hk hkj hj).2⟩
    have h1 := (hle.trans (Set.encard_le_encard hsub)).trans_eq (hIco k)
    have h2 : ((k - 1 : ℕ) : ℕ∞) < k := by exact_mod_cast Nat.sub_lt hk one_pos
    exact absurd h1 (not_le.mpr h2)

end ParetoPeeling.HigherDim
