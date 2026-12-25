import ParetoPeeling.Proofs.Sec8.Thm81Poisson

/-! A high-probability sequence occurs infinitely often almost surely. -/

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace ParetoPeeling.Thm81

/-- No independence or measurability of the events is needed: if the measures of
    their complements tend to zero, they occur infinitely often almost surely. -/
theorem ae_frequently_of_tendsto_measure_compl_zero {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (E : ℕ → Ω → Prop)
    (hE : Tendsto (fun n => P {ω | ¬ E n ω}) atTop (𝓝 0)) :
    ∀ᵐ ω ∂P, ∃ᶠ n in atTop, E n ω := by
  have hz (m : ℕ) : P {ω | ∀ n ≥ m, ¬ E n ω} = 0 := by
    apply nonpos_iff_eq_zero.mp
    apply ge_of_tendsto hE
    filter_upwards [eventually_ge_atTop m] with n hn
    exact measure_mono (fun ω hω => hω n hn)
  rw [ae_iff]
  apply measure_mono_null _ (measure_iUnion_null hz)
  intro ω hω
  simp only [Set.mem_setOf_eq, not_frequently, eventually_atTop] at hω
  simp only [Set.mem_iUnion, Set.mem_setOf_eq]
  exact hω

end ParetoPeeling.Thm81
