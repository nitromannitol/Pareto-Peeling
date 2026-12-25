import ParetoPeeling.Proofs.Sec8.Thm81ShellInduction
import ParetoPeeling.Steps.Thm81.FinitePeeling
import ParetoPeeling.Steps.Thm81.FinitePeelShift

/-! Peeling growth from ordered witness shells in arbitrary positive dimension. -/

open Set
open scoped ENNReal

namespace ParetoPeeling.HigherDim

/-- An ordered family of good shells gives one peel layer per shell,
uniformly on every query whose strict cone witnesses lie in each shell. -/
theorem card_le_heightReal_of_ordered_shells {d : ℕ} (i : Fin d)
    {A : Set (Space d)} (hA : A.Finite) (G : Finset ℕ)
    (shell : ℕ → Set (Space d)) (Q : Set (Space d))
    (hpair : ∀ ℓ j, ℓ ∈ G → j ∈ G → ℓ < j → ∀ x ∈ shell ℓ,
      Thm81.HasStrictSignedConeWitnesses (A ∩ shell j) x)
    (hquery : ∀ j ∈ G, ∀ x ∈ Q,
      Thm81.HasStrictSignedConeWitnesses (A ∩ shell j) x) :
    ∀ x ∈ Q, (G.card : ℝ) ≤ heightReal linfNorm A x := by
  let W : ℕ → Set (Space d) := fun k =>
    if k < G.card then shell (Thm81.decreasingShell G k)
    else if k = G.card then Q else ∅
  have hw : ∀ k x, x ∈ W (k + 1) →
      Thm81.HasStrictSignedConeWitnesses (A ∩ W k) x := by
    intro k x hx
    by_cases hk1 : k + 1 < G.card
    · have hk : k < G.card := by omega
      have hx' : x ∈ shell (Thm81.decreasingShell G (k + 1)) := by
        simpa [W, hk1] using hx
      have hc := hpair (Thm81.decreasingShell G (k + 1)) (Thm81.decreasingShell G k)
        (Thm81.decreasingShell_mem G hk1) (Thm81.decreasingShell_mem G hk)
        (Thm81.decreasingShell_strictAnti G (by omega) hk1) x hx'
      simpa [W, hk] using hc
    · by_cases heq : k + 1 = G.card
      · have hk : k < G.card := by omega
        have hx' : x ∈ Q := by simpa [W, hk1, heq] using hx
        have hc := hquery (Thm81.decreasingShell G k) (Thm81.decreasingShell_mem G hk) x hx'
        simpa [W, hk] using hc
      · simp [W, hk1, heq] at hx
  intro x hx
  have hxW : x ∈ W G.card := by simpa [W] using hx
  have hlevel := Thm81.witness_sets_subset_interior_peel A W hw G.card hxW
  by_cases h0 : G.card = 0
  · simp [h0, heightReal]
  · have hheight := (mem_interior_peel_iff_le_height linfNorm A x (by omega)).1 hlevel
    have hn : G.card ≤ (height linfNorm A x).toNat := by
      apply ENat.coe_le_coe.mp
      rw [ENat.coe_toNat (height_linf_ne_top i hA x)]
      exact hheight
    change (G.card : ℝ) ≤ ((height linfNorm A x).toNat : ℝ)
    exact_mod_cast hn

/-- If every shell point has baseline height `k` in a larger finite cloud,
the shell gain adds to that baseline throughout the query region. -/
theorem baseline_add_card_le_heightReal_of_ordered_shells {d : ℕ} (i : Fin d)
    {A B : Set (Space d)} (hA : A.Finite) (hBA : B ⊆ A) {k : ℕ}
    (hbaseline : ∀ z ∈ B, (k : ℝ) ≤ heightReal linfNorm A z)
    (G : Finset ℕ) (hG : 0 < G.card)
    (shell : ℕ → Set (Space d)) (Q : Set (Space d))
    (hpair : ∀ ℓ j, ℓ ∈ G → j ∈ G → ℓ < j → ∀ x ∈ shell ℓ,
      Thm81.HasStrictSignedConeWitnesses (B ∩ shell j) x)
    (hquery : ∀ j ∈ G, ∀ x ∈ Q,
      Thm81.HasStrictSignedConeWitnesses (B ∩ shell j) x) :
    ∀ x ∈ Q, (k : ℝ) + G.card ≤ heightReal linfNorm A x := by
  intro x hx
  have hsmall := card_le_heightReal_of_ordered_shells i (hA.subset hBA)
    G shell Q hpair hquery x hx
  have hpos : 0 < heightReal linfNorm B x := by
    have : (0 : ℝ) < G.card := by exact_mod_cast hG
    linarith
  have hshift := heightReal_ge_add_of_subcloud i hA hBA hbaseline hpos
  linarith

end ParetoPeeling.HigherDim
