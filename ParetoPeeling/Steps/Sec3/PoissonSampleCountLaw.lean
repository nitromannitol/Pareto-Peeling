import ParetoPeeling.Proofs.Sec1.Realization
import ParetoPeeling.Steps.Sec3.HammersleyEventKernel

/-! # Laws of Poisson sample counts

The number of samples in a measurable set, when the sample size is Poisson,
is itself Poisson with the corresponding restricted mean.
-/

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
namespace ParetoPeeling

open Classical in
/-- A Poisson-sized independent sample has a Poisson count in every
measurable set. -/
theorem poisson_sample_count_law {α : Type*} [MeasurableSpace α]
    (r : ℝ≥0) (ν : Measure α) [IsProbabilityMeasure ν]
    {B : Set α} (hB : MeasurableSet B) :
    ((poissonMeasure r).prod (Measure.infinitePi fun _ : ℕ => ν)).map
      (fun p => ∑ i ∈ Finset.range p.1, if p.2 i ∈ B then 1 else 0) =
      poissonMeasure (r * (ν B).toNNReal) := by
  let f : α → Plane := fun x => if x ∈ B then pt 1 0 else pt 0 0
  let S : Set Plane := {z | z 0 = 1}
  let η := ν.map f
  let F : (ℕ × (ℕ → α)) → PoissonConstruction.Space :=
    fun p => (p.1, fun i => f (p.2 i))
  have hf : Measurable f := Measurable.ite hB measurable_const measurable_const
  have hS : MeasurableSet S := measurableSet_eq_fun (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).continuous.measurable measurable_const
  have hpre : f ⁻¹' S = B := by
    ext x
    by_cases hx : x ∈ B <;> simp [f, S, hx]
  haveI : IsProbabilityMeasure η := Measure.isProbabilityMeasure_map hf.aemeasurable
  have hseq : Measurable (fun Y : ℕ → α => fun i => f (Y i)) :=
    measurable_pi_lambda _ fun i => hf.comp (measurable_pi_apply i)
  have hF : Measurable F := measurable_fst.prodMk (hseq.comp measurable_snd)
  have hmap : ((poissonMeasure r).prod (Measure.infinitePi fun _ : ℕ => ν)).map F =
      PoissonConstruction.law r η := by
    change ((poissonMeasure r).prod (Measure.infinitePi fun _ : ℕ => ν)).map
      (Prod.map id (fun Y : ℕ → α => fun i => f (Y i))) = _
    rw [← Measure.map_prod_map _ _ measurable_id hseq, Measure.map_id,
      Measure.infinitePi_map_pi (fun _ : ℕ => ν) (fun _ => hf)]
    rfl
  have hη : η S = ν B := by
    change ν.map f S = ν B
    rw [Measure.map_apply hf hS, hpre]
  have hreal := PoissonConstruction.map_count_eval r η (B := fun _ : Fin 1 => S)
    (fun _ => hS) (fun i j hij => (hij (Subsingleton.elim i j)).elim) 0
  have hcount : (PoissonConstruction.law r η).map (PoissonConstruction.count S) =
      poissonMeasure (r * (η S).toNNReal) := by
    have hfloor := congrArg (Measure.map Nat.floor) hreal
    have hm : Measurable (fun ω => (PoissonConstruction.count S ω : ℝ)) :=
      Measurable.of_discrete.comp (PoissonConstruction.measurable_count hS)
    rw [Measure.map_map Nat.measurable_floor hm,
      Measure.map_map Nat.measurable_floor Measurable.of_discrete] at hfloor
    simp only [Function.comp_def, Nat.floor_natCast] at hfloor
    change _ = (poissonMeasure (r * (η S).toNNReal)).map id at hfloor
    rw [Measure.map_id] at hfloor
    exact hfloor
  have hcountF : (PoissonConstruction.count S ∘ F) =
      fun p : ℕ × (ℕ → α) => ∑ i ∈ Finset.range p.1, if p.2 i ∈ B then 1 else 0 := by
    funext p
    simp only [Function.comp_apply, PoissonConstruction.count, F, Finset.card_filter]
    apply Finset.sum_congr rfl
    intro i hi
    by_cases hx : p.2 i ∈ B <;> simp [f, S, hx]
  rw [← hcountF, ← Measure.map_map (PoissonConstruction.measurable_count hS) hF, hmap,
    hcount, hη]

/-- The count of a measurable set under a nonatomic Poisson configuration
law is Poisson with its restricted mean. -/
theorem poissonConfigurationLaw_count_law (r : ℝ≥0) (ν : Measure ℝ)
    [IsProbabilityMeasure ν] (hna : ∀ x, ν {x} = 0)
    {B : Set ℝ} (hB : MeasurableSet B) :
    (poissonConfigurationLaw r ν).map (fun A => A.count B) =
      poissonMeasure (r * (ν B).toNNReal) := by
  classical
  rw [poissonConfigurationLaw, Measure.map_map (FinitePointConfiguration.measurable_count hB)
    FinitePointConfiguration.measurable_sample]
  change ((poissonMeasure r).prod (Measure.infinitePi fun _ : ℕ => ν)).map
    (fun p : ℕ × (ℕ → ℝ) => (FinitePointConfiguration.sample p).count B) = _
  have heq : (fun p : ℕ × (ℕ → ℝ) => (FinitePointConfiguration.sample p).count B) =ᵐ[
      (poissonMeasure r).prod (Measure.infinitePi fun _ : ℕ => ν)]
      (fun p => ∑ i ∈ Finset.range p.1, if p.2 i ∈ B then 1 else 0) := by
    filter_upwards [ae_pairwise_distinct_sample r ν hna] with p hp
    simp only [FinitePointConfiguration.count_sample, hp, if_true]
  rw [Measure.map_congr heq, poisson_sample_count_law r ν hB]

end ParetoPeeling
