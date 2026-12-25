import ParetoPeeling.Proofs.Sec8.Thm81Growth

/-! Poisson growth in the thin domain. -/

open Filter MeasureTheory
open scoped Topology

namespace ParetoPeeling.Thm81

set_option maxHeartbeats 400000 in
/-- The thin-domain Poisson family has the lower growth needed for the counterexample. -/
theorem thinDomainPoissonGrowth_holds : ThinDomainPoissonGrowth := by
  unfold ThinDomainPoissonGrowth
  refine ⟨(1 : ℝ) / 256, by norm_num, ?_⟩
  intro δ hδ hδ1
  obtain ⟨Ω, mΩ, P, hP, Y, hY⟩ : ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (_ : IsProbabilityMeasure P) (Y : ℕ → Ω → Set Space3),
      ∀ n, HigherDim.IsPoissonPointProcess P (Y n) (HigherDim.poissonIntensity (thinDomain δ) n) :=
    higherDim_poisson_realization (d := 3) (by norm_num) (thinDomain δ) (thinDomain_isBounded hδ1)
  letI : MeasurableSpace Ω := mΩ
  letI : IsProbabilityMeasure P := hP
  obtain ⟨m, Q, hQ, hQY⟩ := poisson_family_on_sequence_space P Y
    (fun n => HigherDim.poissonIntensity (thinDomain δ) n) hY
  letI : MeasurableSpace (ℕ → Set Space3) := m
  letI : IsProbabilityMeasure Q := hQ
  refine ⟨m, Q, hQ, hQY, ?_⟩
  exact @poisson3_ae_frequently_rescaled_height_lower (ℕ → Set Space3) m Q hQ δ hδ hδ1
    (fun n ω => ω n) hQY

end ParetoPeeling.Thm81
