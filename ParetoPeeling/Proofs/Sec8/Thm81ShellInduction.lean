import ParetoPeeling.Proofs.Sec8.Thm81CellWitnesses
import Mathlib.Data.Finset.Sort

/-! Peeling induction over finitely many occupied shells. -/

namespace ParetoPeeling.Thm81

/-- Enumerate a finite set of shell indices from outside to inside. -/
noncomputable def decreasingShell (G : Finset ℕ) (k : ℕ) : ℕ :=
  if hk : k < G.card then G.orderEmbOfFin rfl (Fin.rev ⟨k, hk⟩) else 0

lemma decreasingShell_mem (G : Finset ℕ) {k : ℕ} (hk : k < G.card) :
    decreasingShell G k ∈ G := by
  simp only [decreasingShell, dif_pos hk]
  exact G.orderEmbOfFin_mem rfl _

lemma decreasingShell_strictAnti (G : Finset ℕ) {j k : ℕ} (hjk : j < k) (hk : k < G.card) :
    decreasingShell G k < decreasingShell G j := by
  have hj : j < G.card := lt_trans hjk hk
  simp only [decreasingShell, dif_pos hj, dif_pos hk]
  apply (G.orderEmbOfFin rfl).strictMono
  rw [Fin.rev_lt_rev]
  exact hjk

/-- An ordered collection of shells gives one peel layer per shell, provided
outer shells supply the inner shells and the origin with strict witnesses. -/
theorem card_le_linf_heightReal_of_ordered_shells {A : Set Space3} (hA : A.Finite)
    (G : Finset ℕ) (shell : ℕ → Set Space3)
    (hpair : ∀ ℓ j, ℓ ∈ G → j ∈ G → ℓ < j → ∀ x ∈ shell ℓ,
      HasStrictSignedConeWitnesses (A ∩ shell j) x)
    (hcenter : ∀ j ∈ G, HasStrictSignedConeWitnesses (A ∩ shell j) 0) :
    (G.card : ℝ) ≤ HigherDim.heightReal HigherDim.linfNorm A 0 := by
  let W : ℕ → Set Space3 := fun k =>
    if k < G.card then shell (decreasingShell G k) else if k = G.card then {0} else ∅
  have hw : ∀ k x, x ∈ W (k + 1) → HasStrictSignedConeWitnesses (A ∩ W k) x := by
    intro k x hx
    by_cases hk1 : k + 1 < G.card
    · have hk : k < G.card := by omega
      have hx' : x ∈ shell (decreasingShell G (k + 1)) := by simpa [W, hk1] using hx
      have hc := hpair (decreasingShell G (k + 1)) (decreasingShell G k)
        (decreasingShell_mem G hk1) (decreasingShell_mem G hk)
        (decreasingShell_strictAnti G (by omega) hk1) x hx'
      simpa [W, hk] using hc
    · by_cases heq : k + 1 = G.card
      · have hk : k < G.card := by omega
        have hx' : x = 0 := by simpa [W, hk1, heq] using hx
        subst x
        have hc := hcenter (decreasingShell G k) (decreasingShell_mem G hk)
        simpa [W, hk] using hc
      · simp [W, hk1, heq] at hx
  apply le_linf_heightReal_of_witness_sets hA W hw
  simp [W]


/-- The union of the eight vertex cells of a physical prism shell. -/
def prismShell (δ h : ℝ) (ℓ : ℕ) : Set Space3 :=
  ⋃ c : Fin 8, prismCell δ h (1 / 8) ℓ c

/-- Every fully occupied shell contributes a layer to the height at the origin. -/
theorem card_le_linf_heightReal_of_occupied_prism_shells
    {δ h : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hh : 0 < h)
    {A : Set Space3} (hA : A.Finite) (G : Finset ℕ)
    (hG : ∀ ℓ ∈ G, ∀ c : Fin 8, (A ∩ prismCell δ h (1 / 8) ℓ c).Nonempty) :
    (G.card : ℝ) ≤ HigherDim.heightReal HigherDim.linfNorm A 0 := by
  apply card_le_linf_heightReal_of_ordered_shells hA G (prismShell δ h)
  · intro ℓ j _ hj hlj x hx
    obtain ⟨c, hc⟩ : ∃ c, x ∈ prismCell δ h (1 / 8) ℓ c := by simpa [prismShell] using hx
    apply prismCell_hasStrictSignedConeWitnesses hδ hδ1 hh hlj hc
    intro d
    obtain ⟨y, hyA, hycell⟩ := hG j hj d
    exact ⟨y, ⟨hyA, by exact Set.mem_iUnion.mpr ⟨d, hycell⟩⟩, hycell⟩
  · intro j hj
    apply prismCell_center_hasStrictSignedConeWitnesses hδ hδ1 hh j
    intro d
    obtain ⟨y, hyA, hycell⟩ := hG j hj d
    exact ⟨y, ⟨hyA, by exact Set.mem_iUnion.mpr ⟨d, hycell⟩⟩, hycell⟩

end ParetoPeeling.Thm81
