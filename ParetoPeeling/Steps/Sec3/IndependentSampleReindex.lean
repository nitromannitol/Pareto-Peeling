import Mathlib.Probability.Independence.InfinitePi

/-! # Independent reindexing of iid samples

An independent, measurable choice of distinct sample indices preserves the
joint law of the choice and the iid sequence.
-/

open MeasureTheory ProbabilityTheory
namespace ParetoPeeling

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

/-- Evaluation at a measurable natural-valued index is jointly measurable. -/
theorem measurable_sequence_eval : Measurable (fun p : (ℕ → α) × ℕ => p.1 p.2) := by
  apply measurable_from_prod_countable_left
  intro n
  exact measurable_pi_apply n

/-- Reindexing an iid sequence by independently selected distinct indices
preserves its joint law with the selection. -/
theorem prod_infinitePi_map_reindex (μ : Measure β) [IsProbabilityMeasure μ]
    (ν : Measure α) [IsProbabilityMeasure ν] (f : β → ℕ → ℕ)
    (hf : ∀ i, Measurable (fun b => f b i)) (hinj : ∀ b, Function.Injective (f b)) :
    (μ.prod (Measure.infinitePi fun _ : ℕ => ν)).map
      (fun p => (p.1, fun i => p.2 (f p.1 i))) =
        μ.prod (Measure.infinitePi fun _ : ℕ => ν) := by
  let Q := Measure.infinitePi (fun _ : ℕ => ν)
  let R : β × (ℕ → α) → β × (ℕ → α) := fun p => (p.1, fun i => p.2 (f p.1 i))
  have hR : Measurable R := by
    apply measurable_fst.prodMk
    apply measurable_pi_lambda
    intro i
    exact measurable_sequence_eval.comp (measurable_snd.prodMk ((hf i).comp measurable_fst))
  change (μ.prod Q).map R = μ.prod Q
  ext s hs
  rw [Measure.map_apply hR hs, Measure.prod_apply (hR hs), Measure.prod_apply hs]
  apply lintegral_congr
  intro b
  have hmap : Q.map (fun (Y : ℕ → α) i => Y (f b i)) = Q :=
    Measure.map_infinitePi_infinitePi_of_inj (hinj b)
  have hm : Measurable (fun (Y : ℕ → α) i => Y (f b i)) :=
    measurable_pi_lambda _ fun i => measurable_pi_apply (f b i)
  change Q ((fun Y => (b, fun i => Y (f b i))) ⁻¹' s) = Q (Prod.mk b ⁻¹' s)
  have hs' : MeasurableSet (Prod.mk b ⁻¹' s) := measurable_prodMk_left hs
  change Q ((fun (Y : ℕ → α) i => Y (f b i)) ⁻¹' (Prod.mk b ⁻¹' s)) = Q (Prod.mk b ⁻¹' s)
  rw [← Measure.map_apply hm hs', hmap]

end ParetoPeeling
