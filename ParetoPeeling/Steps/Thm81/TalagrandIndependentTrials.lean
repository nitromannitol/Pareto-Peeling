import ParetoPeeling.Steps.Thm81.TrialChainMeasurable
import ParetoPeeling.Steps.Thm81.PoissonSelectorIndependence

/-! Talagrand concentration for independent trials on a common probability space. -/

open Set MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace ParetoPeeling.HigherDim

/-- Independent measurable trials on an arbitrary probability space satisfy
the finite-product longest-chain concentration inequality. -/
theorem talagrand_independent_trial_chain_level_bound
    (hTal : TalagrandProductConcentrationInput)
    (ι β Ω : Type) [Fintype ι] [DecidableEq ι] [MeasurableSpace β] [DecidableEq β]
    [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (f : ι → Ω → β) (hf : ∀ i, Measurable (f i)) (hind : iIndepFun f P)
    (r : β → β → Prop) (D : Set β) (hD : MeasurableSet D)
    (hdiag : MeasurableSet {p : β × β | p.1 = p.2})
    (hr : MeasurableSet {p : β × β | r p.1 p.2})
    (a b : ℕ) (ha : 0 < a) (hab : b ≤ a) :
    P.real {ω | trialChainRank r D (fun i => f i ω) ≤ b} *
      P.real {ω | a ≤ trialChainRank r D (fun i => f i ω)} ≤
      Real.exp (-(((a : ℝ) - b)^2) / (4 * a)) := by
  let ν : ι → Measure β := fun i => P.map (f i)
  letI : ∀ i, IsProbabilityMeasure (ν i) := fun i => Measure.isProbabilityMeasure_map (hf i).aemeasurable
  have hpi : P.map (fun ω i => f i ω) = Measure.pi ν :=
    hind.map_fun_eq_pi_map (fun i => (hf i).aemeasurable)
  have hm : Measurable (fun ω i => f i ω) := measurable_pi_lambda _ hf
  have hlow : MeasurableSet {x : ι → β | trialChainRank r D x ≤ b} :=
    (MeasurableSet.of_discrete : MeasurableSet {n : ℕ | n ≤ b}).preimage
      (measurable_trialChainRank r D hD hdiag hr)
  have hhigh : MeasurableSet {x : ι → β | a ≤ trialChainRank r D x} :=
    (MeasurableSet.of_discrete : MeasurableSet {n : ℕ | a ≤ n}).preimage
      (measurable_trialChainRank r D hD hdiag hr)
  have ht := talagrand_trial_chain_level_bound_measurable hTal ι β ν r D hD hdiag hr a b ha hab
  rw [← hpi, Measure.map_apply hm hlow, Measure.map_apply hm hhigh] at ht
  exact ht

end ParetoPeeling.HigherDim
