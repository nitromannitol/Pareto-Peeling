import ParetoPeeling.Proofs.Sec8.Thm81HeightGrowth
import ParetoPeeling.Proofs.Sec8.PoissonRealizationRd

/-! Realization of the Poisson growth estimate on the canonical sequence space. -/

open Filter MeasureTheory ProbabilityTheory
open scoped Topology ENNReal

namespace ParetoPeeling.Thm81

/-- Push a Poisson family forward to the space of its sample sequences. -/
theorem poisson_family_on_sequence_space
    {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Y : ℕ → Ω → Set Space3) (μ : ℕ → Measure Space3)
    (hY : ∀ n, HigherDim.IsPoissonPointProcess P (Y n) (μ n)) :
    ∃ (m : MeasurableSpace (ℕ → Set Space3)) (Q : @Measure (ℕ → Set Space3) m),
      ∃ _ : @IsProbabilityMeasure (ℕ → Set Space3) m Q,
        ∀ n, @HigherDim.IsPoissonPointProcess 3 _ m Q (fun ω => ω n) (μ n) := by
  let T : Ω → ℕ → Set Space3 := fun ω n => Y n ω
  letI : MeasurableSpace (ℕ → Set Space3) := mΩ.map T
  have hT : Measurable T := fun _ hs => hs
  let Q := P.map T
  haveI : IsProbabilityMeasure Q := Measure.isProbabilityMeasure_map hT.aemeasurable
  refine ⟨_, Q, inferInstance, fun n => ?_⟩
  have hm : ∀ B : Set Space3, MeasurableSet B → μ n B < ∞ →
      Measurable (fun ω : ℕ → Set Space3 => (ω n ∩ B).encard) := by
    intro B hB hμB s hs
    exact (hY n).measurable_encard_inter B hB hμB hs
  refine ⟨hm, ?_, ?_⟩
  · intro B hB hμB
    refine ⟨(hm B hB hμB).aemeasurable, ?_⟩
    rw [show Q = P.map T from rfl, Measure.map_map (hm B hB hμB) hT]
    exact (hY n).hasLaw_encard_inter B hB hμB |>.map_eq
  · intro k B hB hμB hdisj
    have hind := (hY n).iIndepFun_encard_inter k B hB hμB hdisj
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul] at hind ⊢
    intro S sets hsets
    have hmeas : ∀ i ∈ S, MeasurableSet ((fun ω : ℕ → Set Space3 =>
        (ω n ∩ B i).encard) ⁻¹' sets i) := fun i hi =>
      hm (B i) (hB i) (hμB i) (hsets i hi)
    rw [show Q = P.map T from rfl, Measure.map_apply hT
      (Finset.measurableSet_biInter S fun i hi => hmeas i hi)]
    simp only [Set.preimage_iInter]
    change P (⋂ i ∈ S, (fun ω => (Y n ω ∩ B i).encard) ⁻¹' sets i) = _
    rw [hind S hsets]
    apply Finset.prod_congr rfl
    intro i hi
    rw [Measure.map_apply hT (hmeas i hi)]
    rfl

end ParetoPeeling.Thm81
