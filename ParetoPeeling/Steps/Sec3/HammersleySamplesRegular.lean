import ParetoPeeling.Steps.Sec3.HammersleyChronologicalCloud

/-! # Regularity of independent Hammersley samples

Independent diffuse time and location sequences have distinct coordinates,
and uniform samples lie in their defining intervals almost surely.
-/

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ProbabilityTheory
namespace ParetoPeeling

/-- A sequence of independent samples from a nonatomic real law is injective
almost surely. -/
theorem ae_injective_infinitePi (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hna : ∀ x, ν {x} = 0) :
    ∀ᵐ Y ∂(Measure.infinitePi fun _ : ℕ => ν), Function.Injective Y := by
  have hpair : ∀ᵐ Y ∂(Measure.infinitePi fun _ : ℕ => ν), Pairwise (fun i j => Y i ≠ Y j) := by
    refine ae_all_iff.2 fun i => ae_all_iff.2 fun j => ?_
    by_cases hij : i = j
    · exact Filter.Eventually.of_forall fun _ h => absurd hij h
    suffices h : ∀ᵐ Y ∂(Measure.infinitePi fun _ : ℕ => ν), Y i ≠ Y j from h.mono fun _ h _ => h
    rw [ae_iff]
    have hset : {Y : ℕ → ℝ | ¬Y i ≠ Y j} =
        (fun Y : ℕ → ℝ => (Y i, Y j)) ⁻¹' diagonal ℝ := by
      ext Y
      simp
    rw [hset, ← Measure.map_apply (by fun_prop) measurableSet_diagonal,
      Measure.infinitePi_map_eval_prod hij, Measure.prod_apply measurableSet_diagonal]
    have h : ∀ x : ℝ, Prod.mk x ⁻¹' diagonal ℝ = {x} := fun x => by ext y; simp [eq_comm]
    simp [h, hna]
  filter_upwards [hpair] with Y hY i j hij
  by_contra hne
  exact hY hne hij

/-- Coordinates of an iid product-law sequence form an iid sequence with
the second marginal. -/
theorem measurePreserving_infinitePi_snd {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) [IsProbabilityMeasure μ] (ν : Measure β) [IsProbabilityMeasure ν] :
    MeasurePreserving (fun Y : ℕ → α × β => fun i => (Y i).2)
      (Measure.infinitePi fun _ : ℕ => μ.prod ν) (Measure.infinitePi fun _ : ℕ => ν) := by
  refine ⟨measurable_pi_lambda _ fun i => measurable_snd.comp (measurable_pi_apply i), ?_⟩
  rw [Measure.infinitePi_map_pi (fun _ : ℕ => μ.prod ν) (fun _ => measurable_snd)]
  simp

/-- With independent uniform time and event data, all times and event
locations are distinct and lie in their respective sampling intervals. -/
theorem ae_hammersleySamples_regular (T L : ℝ) (hT : 0 < T) (hL : 0 < L)
    (p : unitInterval) (r : ℝ≥0) :
    let τ := realIntervalLaw T
    let ν := realIntervalLaw L
    letI : IsProbabilityMeasure τ := realIntervalLaw_isProbabilityMeasure hT
    letI : IsProbabilityMeasure ν := realIntervalLaw_isProbabilityMeasure hL
    ∀ᵐ q ∂((poissonMeasure r).prod ((Measure.infinitePi fun _ : ℕ => τ).prod
      (Measure.infinitePi fun _ : ℕ => (bernoulliMeasure true false p).prod ν))),
      Function.Injective q.2.1 ∧ Function.Injective (fun i => (q.2.2 i).2) ∧
        (∀ i, q.2.1 i ∈ Ioc 0 T) ∧ (∀ i, (q.2.2 i).2 ∈ Ioc 0 L) := by
  dsimp only
  let τ := realIntervalLaw T
  let ν := realIntervalLaw L
  letI : IsProbabilityMeasure τ := realIntervalLaw_isProbabilityMeasure hT
  letI : IsProbabilityMeasure ν := realIntervalLaw_isProbabilityMeasure hL
  let B := (bernoulliMeasure true false p).prod ν
  let Qt := Measure.infinitePi (fun _ : ℕ => τ)
  let Qe := Measure.infinitePi (fun _ : ℕ => B)
  have ht : ∀ᵐ Y ∂Qt, Function.Injective Y := ae_injective_infinitePi τ (realIntervalLaw_singleton T)
  have hx : ∀ᵐ Y ∂Qe, Function.Injective (fun i => (Y i).2) :=
    (measurePreserving_infinitePi_snd (bernoulliMeasure true false p) ν).quasiMeasurePreserving.tendsto_ae
      (ae_injective_infinitePi ν (realIntervalLaw_singleton L))
  have hts : ∀ᵐ Y ∂Qt, ∀ i, Y i ∈ Ioc 0 T := by
    apply ae_all_iff.2
    intro i
    exact (measurePreserving_eval_infinitePi (fun _ : ℕ => τ) i).quasiMeasurePreserving.tendsto_ae
      (realIntervalLaw_ae_mem T)
  have hxs : ∀ᵐ Y ∂Qe, ∀ i, (Y i).2 ∈ Ioc 0 L := by
    apply ae_all_iff.2
    intro i
    exact ((Measure.quasiMeasurePreserving_snd : Measure.QuasiMeasurePreserving Prod.snd B ν).comp
      (measurePreserving_eval_infinitePi (fun _ : ℕ => B) i).quasiMeasurePreserving).tendsto_ae
        (realIntervalLaw_ae_mem L)
  have ht' := (Measure.quasiMeasurePreserving_fst : Measure.QuasiMeasurePreserving Prod.fst (Qt.prod Qe) Qt).tendsto_ae ht
  have hx' := (Measure.quasiMeasurePreserving_snd : Measure.QuasiMeasurePreserving Prod.snd (Qt.prod Qe) Qe).tendsto_ae hx
  have hts' := (Measure.quasiMeasurePreserving_fst : Measure.QuasiMeasurePreserving Prod.fst (Qt.prod Qe) Qt).tendsto_ae hts
  have hxs' := (Measure.quasiMeasurePreserving_snd : Measure.QuasiMeasurePreserving Prod.snd (Qt.prod Qe) Qe).tendsto_ae hxs
  have ha : ∀ᵐ q ∂Qt.prod Qe, Function.Injective q.1 ∧ Function.Injective (fun i => (q.2 i).2) ∧
      (∀ i, q.1 i ∈ Ioc 0 T) ∧ (∀ i, (q.2 i).2 ∈ Ioc 0 L) := by
    filter_upwards [ht', hx', hts', hxs'] with q h1 h2 h3 h4
    exact ⟨h1, h2, h3, h4⟩
  exact Measure.quasiMeasurePreserving_snd.tendsto_ae ha

end ParetoPeeling
