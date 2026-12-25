import ParetoPeeling.Steps.Thm81.FinitePeelShift

/-! The finite-cloud baseline estimate in rescaled height. -/

namespace ParetoPeeling.HigherDim

/-- Positive subcloud growth adds to an integer baseline after rescaling. -/
theorem rescaledHeight_ge_add_of_subcloud {d : ℕ} (i : Fin d) {n : ℕ} (hn : 0 < n)
    {A B : Set (Space d)} (hA : A.Finite) (hBA : B ⊆ A) {k : ℕ}
    (hlevel : ∀ z ∈ B, (k : ℝ) ≤ heightReal linfNorm A z)
    {x : Space d} (hx : 0 < rescaledHeight linfNorm n B x) :
    ((n : ℝ) ^ (-(1 / (d : ℝ)))) * (k : ℝ) + rescaledHeight linfNorm n B x ≤
      rescaledHeight linfNorm n A x := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hs : 0 < (n : ℝ) ^ (-(1 / (d : ℝ))) := Real.rpow_pos_of_pos hn' _
  have hx' : 0 < heightReal linfNorm B x := by
    rw [rescaledHeight] at hx
    exact pos_of_mul_pos_right hx hs.le
  have hh := heightReal_ge_add_of_subcloud i hA hBA hlevel hx'
  have hm := mul_le_mul_of_nonneg_left hh hs.le
  simpa [rescaledHeight, mul_add] using hm

end ParetoPeeling.HigherDim
