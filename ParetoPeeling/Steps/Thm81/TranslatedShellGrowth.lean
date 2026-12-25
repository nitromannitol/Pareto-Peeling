import ParetoPeeling.Steps.Thm81.PeelTranslation
import ParetoPeeling.Steps.Thm81.IsotropicShellGeometry

/-! Isotropic shell growth at arbitrary centers and above a baseline. -/

open Set

namespace ParetoPeeling.HigherDim

/-- Occupied isotropic shells around an arbitrary center force uniform
peeling growth on the central coordinate box. -/
theorem card_le_heightReal_of_translated_isotropic_shells {d : ℕ} (i : Fin d)
    {A : Set (Space d)} (hA : A.Finite) (a : Space d) {h ε : ℝ}
    (hh : 0 < h) (hε : 0 ≤ ε) (hgap : 4 * ε < h) (G : Finset ℕ)
    (hocc : ∀ j ∈ G, ∀ k s,
      (A ∩ (fun z : Space d => z - a) ⁻¹' isotropicShellCell h ε j k s).Nonempty)
    {x : Space d} (hx : ∀ k, |(x - a) k| ≤ ε) :
    (G.card : ℝ) ≤ heightReal linfNorm A x := by
  have hoccr : ∀ j ∈ G, ∀ k s,
      (((fun z : Space d => z - a) '' A) ∩ isotropicShellCell h ε j k s).Nonempty := by
    intro j hj k s
    obtain ⟨z, hzA, hzcell⟩ := hocc j hj k s
    exact ⟨z - a, ⟨⟨z, hzA, rfl⟩, hzcell⟩⟩
  have hg := card_le_heightReal_of_occupied_isotropic_shells i (hA.image _)
    hh hε hgap G hoccr hx
  rwa [heightReal_linf_translate] at hg

/-- Fully occupied shells add their number of levels to any common baseline
of their sampled points in the larger cloud. -/
theorem baseline_add_card_le_heightReal_of_isotropic_shells {d : ℕ} (i : Fin d)
    {A B : Set (Space d)} (hA : A.Finite) (hBA : B ⊆ A) {k : ℕ}
    (hbaseline : ∀ z ∈ B, (k : ℝ) ≤ heightReal linfNorm A z)
    {h ε : ℝ} (hh : 0 < h) (hε : 0 ≤ ε) (hgap : 4 * ε < h)
    (G : Finset ℕ) (hG : 0 < G.card)
    (hocc : ∀ j ∈ G, ∀ i s, (B ∩ isotropicShellCell h ε j i s).Nonempty)
    {x : Space d} (hx : ∀ i, |x i| ≤ ε) :
    (k : ℝ) + G.card ≤ heightReal linfNorm A x := by
  apply baseline_add_card_le_heightReal_of_ordered_shells i hA hBA hbaseline
    G hG (isotropicShell h ε) {x | ∀ i, |x i| ≤ ε} ?_ ?_ x hx
  · intro ℓ j _ hj hlj z hz
    exact isotropicShell_witnesses hh hε hgap hlj (hocc j hj) hz
  · intro j hj z hz
    exact isotropicShell_central_witnesses hh hε hgap j (hocc j hj) hz

/-- The shell increment above a common baseline holds at any center. -/
theorem baseline_add_card_le_heightReal_of_translated_isotropic_shells {d : ℕ} (i : Fin d)
    {A B : Set (Space d)} (hA : A.Finite) (hBA : B ⊆ A) {k : ℕ}
    (hbaseline : ∀ z ∈ B, (k : ℝ) ≤ heightReal linfNorm A z)
    (a : Space d) {h ε : ℝ} (hh : 0 < h) (hε : 0 ≤ ε) (hgap : 4 * ε < h)
    (G : Finset ℕ) (hG : 0 < G.card)
    (hocc : ∀ j ∈ G, ∀ l s,
      (B ∩ (fun z : Space d => z - a) ⁻¹' isotropicShellCell h ε j l s).Nonempty)
    {x : Space d} (hx : ∀ l, |(x - a) l| ≤ ε) :
    (k : ℝ) + G.card ≤ heightReal linfNorm A x := by
  have hg := card_le_heightReal_of_translated_isotropic_shells i (hA.subset hBA)
    a hh hε hgap G hocc hx
  have hp : 0 < heightReal linfNorm B x := by
    have : (0 : ℝ) < G.card := by exact_mod_cast hG
    linarith
  have hb := heightReal_ge_add_of_subcloud i hA hBA hbaseline hp
  linarith

end ParetoPeeling.HigherDim
