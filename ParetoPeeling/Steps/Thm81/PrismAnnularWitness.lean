import ParetoPeeling.Steps.Thm81.PrismCentralWitness

/-! Strict-cone witnesses for a fixed central box inside prism shells. -/

open Set

namespace ParetoPeeling.HigherDim

/-- A shell vertex cell embeds in a wider cell at the same radius. -/
theorem prismShellCell_subset_central_radius {d : ℕ} (i j : Fin d)
    (h ε q : ℝ) (hεq : ε ≤ q) (m : ℕ) (t : Bool) (a : Fin d) (s : Bool) :
    prismShellCell i j h ε m t a s ⊆
      prismShellCell i j (((m : ℝ) + 1) * h) q 0 t a s := by
  intro x hx k
  have hk := hx k
  have heq : prismShellCenter i j (((m : ℝ) + 1) * h) 0 t a s k =
      prismShellCenter i j h m t a s k := by
    simp [prismShellCenter]
  rw [heq]
  exact le_trans hk hεq

/-- An occupied shell sufficiently far from a central box supplies all
strict signed-cone witnesses to each point of that box. -/
theorem physicalPrismShell_annular_witnesses {d : ℕ} (i j : Fin d) (hji : j ≠ i)
    (δ h ε q : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hq : 0 ≤ q)
    (hεq : ε ≤ q) (m : ℕ) (hgap : 8 * q < ((m : ℝ) + 1) * h)
    {A : Set (Space d)}
    (hocc : ∀ t a, a ≠ i → ∀ s, ∃ y ∈ prismShellCell i j h ε m t a s,
      prismLinear i j δ y ∈ A)
    {x : Space d} (hx : ∀ k, |x k| ≤ q) :
    Thm81.HasStrictSignedConeWitnesses (A ∩ physicalPrismShell i j δ h ε m)
      (prismLinear i j δ x) := by
  let R : ℝ := ((m : ℝ) + 1) * h
  have hR : 0 < R := by dsimp [R]; linarith
  have hocc' : ∀ t a, a ≠ i → ∀ s,
      ∃ y ∈ prismShellCell i j R q 0 t a s,
        prismLinear i j δ y ∈ A ∩ physicalPrismShell i j δ h ε m := by
    intro t a hai s
    obtain ⟨y, hy, hyA⟩ := hocc t a hai s
    refine ⟨y, prismShellCell_subset_central_radius i j h ε q hεq m t a s hy,
      hyA, t, a, s, y, hy, rfl⟩
  have hw := physicalPrismShell_central_witnesses i j hji δ R q hδ hδ1 hR hq hgap 0 hocc' hx
  intro k
  obtain ⟨⟨y, ⟨hy, _⟩, hyp⟩, ⟨z, ⟨hz, _⟩, hzn⟩⟩ := hw k
  exact ⟨⟨y, hy, hyp⟩, ⟨z, hz, hzn⟩⟩

/-- Occupied annular prism shells give one peel layer each throughout a fixed
central normalized box. -/
theorem card_le_heightReal_of_physicalPrismShells_on_fixed_box {d : ℕ}
    (i j : Fin d) (hji : j ≠ i) (δ h ε q : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hh : 0 < h) (hε : 0 ≤ ε) (hgap : 8 * ε < h) (hq : 0 ≤ q)
    (hεq : ε ≤ q) {A : Set (Space d)} (hA : A.Finite) (G : Finset ℕ)
    (hradius : ∀ m ∈ G, 8 * q < ((m : ℝ) + 1) * h)
    (hocc : ∀ m ∈ G, ∀ t a, a ≠ i → ∀ s,
      ∃ y ∈ prismShellCell i j h ε m t a s, prismLinear i j δ y ∈ A) :
    ∀ x : Space d, (∀ k, |x k| ≤ q) →
      (G.card : ℝ) ≤ heightReal linfNorm A (prismLinear i j δ x) := by
  let Q : Set (Space d) := {z | ∃ x : Space d, (∀ k, |x k| ≤ q) ∧ prismLinear i j δ x = z}
  have hbound := card_le_heightReal_of_ordered_shells i hA G (physicalPrismShell i j δ h ε) Q
    (by
      intro ℓ m _ hm hlt x hx
      exact physicalPrismShell_witnesses i j hji δ h ε hδ hδ1 hh hε hgap hlt (hocc m hm) hx)
    (by
      intro m hm z hz
      obtain ⟨x, hx, rfl⟩ := hz
      exact physicalPrismShell_annular_witnesses i j hji δ h ε q hδ hδ1 hq hεq m
        (hradius m hm) (hocc m hm) hx)
  intro x hx
  exact hbound _ ⟨x, hx, rfl⟩

end ParetoPeeling.HigherDim
