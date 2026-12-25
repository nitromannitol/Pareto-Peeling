import ParetoPeeling.Steps.Thm81.PrismShellReflection
import ParetoPeeling.Steps.Thm81.OrderedShellGrowth

/-! Ordered strict-cone witnesses for physical prism shells. -/

open Set

namespace ParetoPeeling.HigherDim

/-- The physical image of the normalized prism shell vertex cells. -/
def physicalPrismShell {d : ℕ} (i j : Fin d) (δ h ε : ℝ) (n : ℕ) :
    Set (Space d) :=
  {z | ∃ t a s y, y ∈ prismShellCell i j h ε n t a s ∧ prismLinear i j δ y = z}

/-- Every occupied outer prism shell supplies all strict signed-cone
witnesses to each point of an inner shell. -/
theorem physicalPrismShell_witnesses {d : ℕ} (i j : Fin d) (hji : j ≠ i)
    (δ h ε : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hh : 0 < h) (hε : 0 ≤ ε)
    (hgap : 8 * ε < h) {n m : ℕ} (hnm : n < m) {A : Set (Space d)}
    (hocc : ∀ t a, a ≠ i → ∀ s, ∃ y ∈ prismShellCell i j h ε m t a s,
      prismLinear i j δ y ∈ A)
    {x : Space d} (hx : x ∈ physicalPrismShell i j δ h ε n) :
    Thm81.HasStrictSignedConeWitnesses (A ∩ physicalPrismShell i j δ h ε m) x := by
  obtain ⟨t, a, s, u, hu, rfl⟩ := hx
  have hg4 : 4 * ε < h := by linarith
  have pack : ∀ t' a' s' y, y ∈ prismShellCell i j h ε m t' a' s' →
      prismLinear i j δ y ∈ A → prismLinear i j δ y ∈ A ∩ physicalPrismShell i j δ h ε m := by
    intro t' a' s' y hy hyA
    exact ⟨hyA, ⟨t', a', s', y, hy, rfl⟩⟩
  obtain ⟨yp, hyp, hypA⟩ := hocc true j hji true
  obtain ⟨zp, hzp, hzpA⟩ := hocc false j hji true
  obtain ⟨yn, hyn, hynA⟩ := hocc false j hji false
  obtain ⟨zn, hzn, hznA⟩ := hocc true j hji false
  have hp := prismShellCell_longitudinal_witnesses i j hji δ h ε hδ hh hε hg4 hnm t a s hu hyp hzp
  have hn := prismShellCell_negative_longitudinal_witnesses i j hji δ h ε hδ hh hε hg4 hnm t a s hu hyn hzn
  have hstrict (k : Fin d) (b : Bool) : ∃ y ∈ A ∩ physicalPrismShell i j δ h ε m,
      y - prismLinear i j δ u ∈ strictCone k b := by
    by_cases hki : k = i
    · subst k
      cases b
      · exact ⟨_, pack false j false yn hyn hynA, hn.1⟩
      · exact ⟨_, pack true j true yp hyp hypA, hp.1⟩
    · by_cases hkj : k = j
      · subst k
        cases b
        · exact ⟨_, pack true j false zn hzn hznA, hn.2⟩
        · exact ⟨_, pack false j true zp hzp hzpA, hp.2⟩
      · cases b
        · obtain ⟨v, hv, hvA⟩ := hocc t k hki false
          exact ⟨_, pack t k false v hv hvA,
            prismShellCell_negative_transverse_witness i j k hji hki hkj δ h ε
              (le_of_lt hδ) hδ1 hh hε hgap hnm t a s hu hv⟩
        · obtain ⟨v, hv, hvA⟩ := hocc t k hki true
          exact ⟨_, pack t k true v hv hvA,
            prismShellCell_transverse_witness i j k hji hki hkj δ h ε
              (le_of_lt hδ) hδ1 hh hε hgap hnm t a s hu hv⟩
  intro k
  obtain ⟨v, hv, hp'⟩ := hstrict k true
  obtain ⟨w, hw, hn'⟩ := hstrict k false
  exact ⟨⟨v, hv, by simpa [strictCone, signedCoord] using hp'⟩,
    ⟨w, hw, by simpa [strictCone, signedCoord] using hn'⟩⟩

/-- Occupied prism shells outside an inner shell give one peeling layer per
occupied shell, uniformly over the inner shell. -/
theorem card_le_heightReal_of_physicalPrismShells {d : ℕ} (i j : Fin d) (hji : j ≠ i)
    (δ h ε : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hh : 0 < h) (hε : 0 ≤ ε)
    (hgap : 8 * ε < h) {A : Set (Space d)} (hA : A.Finite)
    (G : Finset ℕ) (n : ℕ) (houtside : ∀ m ∈ G, n < m)
    (hocc : ∀ m ∈ G, ∀ t a, a ≠ i → ∀ s,
      ∃ y ∈ prismShellCell i j h ε m t a s, prismLinear i j δ y ∈ A) :
    ∀ x ∈ physicalPrismShell i j δ h ε n, (G.card : ℝ) ≤ heightReal linfNorm A x := by
  apply card_le_heightReal_of_ordered_shells i hA G (physicalPrismShell i j δ h ε)
    (physicalPrismShell i j δ h ε n)
  · intro ℓ m _ hm hℓm x hx
    exact physicalPrismShell_witnesses i j hji δ h ε hδ hδ1 hh hε hgap hℓm (hocc m hm) hx
  · intro m hm x hx
    exact physicalPrismShell_witnesses i j hji δ h ε hδ hδ1 hh hε hgap (houtside m hm) (hocc m hm) hx

end ParetoPeeling.HigherDim
