import ParetoPeeling.Steps.Corrected.GeneralCorollariesTransport

/-! # Mapping Poisson clouds through mass coordinates -/

open Set MeasureTheory ProbabilityTheory

namespace ParetoPeeling

/-- An injective measurable transformation maps a Poisson cloud to a Poisson
cloud with the pushforward intensity measure. -/
theorem IsPoissonPointProcess.image_of_injective
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Set Plane}
    {μ : Measure Plane} (hX : IsPoissonPointProcess P X μ)
    {T : Plane → Plane} (hT : Measurable T) (hinj : Function.Injective T) :
    IsPoissonPointProcess P (fun ω => T '' X ω) (μ.map T) := by
  have hcount (B : Set Plane) (ω : Ω) :
      (T '' X ω ∩ B).encard = (X ω ∩ T ⁻¹' B).encard := by
    rw [← Set.image_inter_preimage, hinj.encard_image]
  have hmap (B : Set Plane) (hB : MeasurableSet B) :
      μ.map T B = μ (T ⁻¹' B) := Measure.map_apply hT hB
  refine ⟨?_, ?_, ?_⟩
  · intro B hB hfinite
    simpa only [hcount] using hX.measurable_encard_inter (T ⁻¹' B)
      (hT hB) (by simpa only [hmap B hB] using hfinite)
  · intro B hB hfinite
    simpa only [hcount, hmap B hB] using hX.hasLaw_encard_inter (T ⁻¹' B)
      (hT hB) (by simpa only [hmap B hB] using hfinite)
  · intro k B hB hfinite hdisj
    have hd : Pairwise (Function.onFun Disjoint (fun i => T ⁻¹' B i)) := by
      intro i j hij
      exact Disjoint.preimage T (hdisj hij)
    simpa only [hcount] using hX.iIndepFun_encard_inter k (fun i => T ⁻¹' B i)
      (fun i => hT (hB i)) (fun i => by simpa only [hmap (B i) (hB i)] using hfinite i) hd

end ParetoPeeling
