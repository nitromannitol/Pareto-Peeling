import ParetoPeeling.Steps.Thm81.ComparisonSteps

/-! Stability of finite witnesses under lower half-relaxed limits. -/

open Set Filter
open scoped Topology

namespace ParetoPeeling.HigherDim

/-- Finite witnesses pass to a lower half-relaxed limit when recovering
sequences exist and the limit is an eventual lower bound at each fixed point. -/
theorem hasFiniteWitnessProperty_of_recovery {d : ℕ}
    (u : ℕ → Space d → ℝ) (c : Space d → ℝ)
    (hu : ∀ n, HasFiniteWitnessProperty (u n))
    (hlow : ∀ z ε, 0 < ε → ∀ᶠ n in atTop, c z - ε ≤ u n z)
    (hrec : ∀ x, ∃ (m : ℕ → ℕ) (y : ℕ → Space d),
      Tendsto m atTop atTop ∧ Tendsto y atTop (𝓝 x) ∧
        Tendsto (fun n => u (m n) (y n)) atTop (𝓝 (c x))) :
    HasFiniteWitnessProperty c := by
  intro F hF x hx
  obtain ⟨m, y, hm, hy, hlim⟩ := hrec x
  have hyF : ∀ᶠ n in atTop, y n ∈ interior (paretoHull linfNorm (F : Set (Space d))) :=
    hy.eventually (isOpen_interior.mem_nhds hx)
  have hwit : ∀ᶠ n in atTop, ∃ z ∈ F, u (m n) z ≤ u (m n) (y n) := by
    filter_upwards [hyF] with n hn
    exact hu (m n) F hF (y n) hn
  obtain ⟨z, hzF, hzfreq⟩ := (frequently_exists_finset F).mp hwit.frequently
  refine ⟨z, hzF, ?_⟩
  by_contra h
  have hlt : c x < c z := lt_of_not_ge h
  let ε := (c z - c x) / 3
  have hε : 0 < ε := by dsimp [ε]; linarith
  have hlow' : ∀ᶠ n in atTop, c z - ε ≤ u (m n) z := hm.eventually (hlow z ε hε)
  have hhigh : ∀ᶠ n in atTop, u (m n) (y n) < c x + ε :=
    hlim.eventually_lt_const (by linarith)
  obtain ⟨n, hn, hnl, hnh⟩ := (hzfreq.and_eventually (hlow'.and hhigh)).exists
  dsimp [ε] at hnl hnh
  linarith

end ParetoPeeling.HigherDim
