import ParetoPeeling.Steps.Thm81.PoissonMapping
import ParetoPeeling.Steps.Thm81.FiniteCloudEvent

/-! Recentering bounded-domain Poisson clouds. -/

open Set MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace ParetoPeeling.HigherDim

/-- Translation carries the restricted constant intensity to the translated domain. -/
theorem poissonIntensity_map_sub {d : ℕ} (U : Set (Space d)) (n : ℕ) (a : Space d) :
    (poissonIntensity U n).map (fun z => z - a) =
      poissonIntensity ((fun z => a + z) ⁻¹' U) n := by
  let e : Space d ≃ᵐ Space d := MeasurableEquiv.addLeft (-a)
  have he : (e : Space d → Space d) = fun z => z - a := by
    funext z
    simp only [e, MeasurableEquiv.coe_addLeft]
    abel
  rw [← he]
  apply Measure.ext
  intro B hB
  rw [Measure.map_apply e.measurable hB, poissonIntensity, poissonIntensity,
    MeasureTheory.withDensity_const, MeasureTheory.withDensity_const,
    Measure.smul_apply, Measure.smul_apply,
    Measure.restrict_apply (hB.preimage e.measurable), Measure.restrict_apply hB]
  congr 1
  have hset : (fun z : Space d => a + z) ⁻¹' (e ⁻¹' B ∩ U) =
      B ∩ (fun z : Space d => a + z) ⁻¹' U := by
    ext z
    simp only [mem_preimage, mem_inter_iff, he]
    have : a + z - a = z := by abel
    rw [this]
  rw [← measure_preimage_add volume a (e ⁻¹' B ∩ U), hset]

/-- Recentering a Poisson cloud recenters its domain and preserves intensity. -/
theorem poisson_recenter_restricted {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Y : Ω → Set (Space d)} {U : Set (Space d)} {n : ℕ}
    (hY : IsPoissonPointProcess P Y (poissonIntensity U n)) (a : Space d) :
    IsPoissonPointProcess P (fun ω => (fun z => z - a) '' Y ω)
      (poissonIntensity ((fun z => a + z) ⁻¹' U) n) := by
  let e : Space d ≃ᵐ Space d := MeasurableEquiv.addLeft (-a)
  have he : (e : Space d → Space d) = fun z => z - a := by
    funext z
    simp only [e, MeasurableEquiv.coe_addLeft]
    abel
  have hp := poisson_map_measurableEquiv hY e
  simpa only [he, poissonIntensity_map_sub] using hp

end ParetoPeeling.HigherDim
