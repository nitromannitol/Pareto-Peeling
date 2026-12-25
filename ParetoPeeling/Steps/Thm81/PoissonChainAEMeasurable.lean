import ParetoPeeling.Steps.Thm81.PoissonIntensityConcentration
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! Almost-everywhere measurability of Poisson chain height. -/

open Set MeasureTheory ProbabilityTheory Filter
open scoped ENNReal BigOperators Topology

namespace ParetoPeeling.HigherDim

/-- Chain height is almost everywhere measurable when the region has finite
partitions whose collision probabilities tend to zero. -/
theorem poisson_chainHeight_aemeasurable_of_vanishing_partition
    {d : ℕ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → Set (Space d)} {μ : Measure (Space d)}
    (hX : IsPoissonPointProcess P X μ) (D : Set (Space d))
    (ι : ℕ → Type) [∀ n, Fintype (ι n)] (C : ∀ n, ι n → Set (Space d))
    (hC : ∀ n i, MeasurableSet (C n i)) (hfin : ∀ n i, μ (C n i) < ∞)
    (hcover : ∀ n, (⋃ i, C n i) = D)
    (hmesh : Tendsto (fun n => ∑ i, (μ (C n i)).toReal ^ 2) atTop (𝓝 0))
    (r : Space d → Space d → Prop)
    (hr : MeasurableSet {p : Space d × Space d | r p.1 p.2}) :
    AEMeasurable (fun ω => ((X ω ∩ D).chainHeight r).toNat) P := by
  classical
  let F : ℕ → Ω → ℕ := fun n ω => trialChainRank (trialOutputRel r)
    (Set.range (Sum.inl : Space d → Space d ⊕ Unit))
    (fun i => singletonCellOutput (X ω ∩ C n i))
  have hdiag : MeasurableSet {p : Space d × Space d | p.1 = p.2} :=
    isClosed_eq continuous_fst continuous_snd |>.measurableSet
  have hm (n : ℕ) : Measurable (F n) := by
    apply (measurable_trialChainRank (trialOutputRel r) (Set.range Sum.inl)
      measurableSet_range_inl (measurableSet_trialOutputDiag hdiag)
      (measurableSet_trialOutputRel r hr)).comp
    exact measurable_pi_lambda _ (fun i => poisson_measurable_singletonCellOutput hX
      (C n i) (hC n i) (hfin n i))
  have hconv : TendstoInMeasure P F atTop
      (fun ω => ((X ω ∩ D).chainHeight r).toNat) := by
    rw [tendstoInMeasure_iff_measureReal_dist]
    intro ε hε
    apply squeeze_zero (fun n => measureReal_nonneg) _ hmesh
    intro n
    calc
      P.real {ω | ε ≤ dist (F n ω) (((X ω ∩ D).chainHeight r).toNat)} ≤
          P.real {ω | ∃ i, 2 ≤ (X ω ∩ C n i).encard} := by
        apply measureReal_mono ?_ (by finiteness)
        intro ω hω
        by_contra hn
        have hc : ∀ i, (X ω ∩ C n i).encard ≤ 1 := by
          intro i
          have hi : ¬ (2 : ℕ∞) ≤ (X ω ∩ C n i).encard := fun h => hn ⟨i, h⟩
          simpa using lt_of_not_ge hi
        have heq := singletonCellOutput_trialChainRank_eq r (X ω) (C n) hc
        rw [hcover n] at heq
        change ε ≤ dist (F n ω) (((X ω ∩ D).chainHeight r).toNat) at hω
        change F n ω = _ at heq
        rw [heq, dist_self] at hω
        linarith
      _ ≤ ∑ i, (μ (C n i)).toReal ^ 2 :=
        poisson_real_some_cell_count_ge_two_le hX (C n) (hC n) (hfin n)
  exact hconv.aemeasurable (fun n => (hm n).aemeasurable)

/-- For a locally finite regular intensity with null singletons, chain height
on a measurable subset of a compact set is almost everywhere measurable. -/
theorem poisson_chainHeight_aemeasurable_of_compact_cover
    {d : ℕ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → Set (Space d)} {μ : Measure (Space d)}
    [IsLocallyFiniteMeasure μ] [Measure.InnerRegularCompactLTTop μ] [NullSingletonClass μ]
    (hX : IsPoissonPointProcess P X μ) (D K : Set (Space d))
    (hD : MeasurableSet D) (hfin : μ D < ∞) (hK : IsCompact K) (hDK : D ⊆ K)
    (r : Space d → Space d → Prop)
    (hr : MeasurableSet {p : Space d × Space d | r p.1 p.2}) :
    AEMeasurable (fun ω => ((X ω ∩ D).chainHeight r).toNat) P := by
  classical
  have hp : ∀ n : ℕ, ∃ (k : ℕ) (C : Fin k → Set (Space d)),
      (∀ i, MeasurableSet (C i)) ∧ Pairwise (Function.onFun Disjoint C) ∧
      (⋃ i, C i) = D ∧ (∀ i, μ (C i) < ∞) ∧
      (∀ i, (μ (C i)).toReal ≤ 1 / ((n : ℝ) + 1)) ∧
      (∑ i, (μ (C i)).toReal ^ 2) ≤ (1 / ((n : ℝ) + 1)) * (μ D).toReal := by
    intro n
    apply exists_small_mass_finite_partition D K hD hfin hK hDK
    positivity
  choose k C hm hd hc hf hsmall hs using hp
  have hlim : Tendsto (fun n : ℕ => (1 / ((n : ℝ) + 1)) * (μ D).toReal) atTop (𝓝 0) := by
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const (μ D).toReal
  have hmesh : Tendsto (fun n => ∑ i, (μ (C n i)).toReal ^ 2) atTop (𝓝 0) := by
    apply squeeze_zero (fun n => Finset.sum_nonneg fun _ _ => sq_nonneg _) hs hlim
  exact poisson_chainHeight_aemeasurable_of_vanishing_partition hX D (fun n => Fin (k n)) C
    hm hf hc hmesh r hr

/-- Poisson chain height is almost everywhere measurable for the intensity
used in the scaling limit and a bounded measurable region. -/
theorem poisson_intensity_chainHeight_aemeasurable
    {d : ℕ} [NeZero d] {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → Set (Space d)} (U : Set (Space d)) (n : ℕ)
    (hX : IsPoissonPointProcess P X (poissonIntensity U n)) (D : Set (Space d))
    (hD : MeasurableSet D) (hb : Bornology.IsBounded D)
    (r : Space d → Space d → Prop)
    (hr : MeasurableSet {p : Space d × Space d | r p.1 p.2}) :
    AEMeasurable (fun ω => ((X ω ∩ D).chainHeight r).toNat) P := by
  letI : Nonempty (Fin d) := ⟨⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩⟩
  letI : IsLocallyFiniteMeasure (poissonIntensity U n) :=
    IsLocallyFiniteMeasure.withDensity_ofReal continuous_const
  letI : Measure.InnerRegularCompactLTTop (poissonIntensity U n) := by
    unfold poissonIntensity
    rw [withDensity_const]
    infer_instance
  letI : NullSingletonClass (poissonIntensity U n) := by
    unfold poissonIntensity
    infer_instance
  have hcompact : IsCompact (closure D) := hb.isCompact_closure
  have hfin : poissonIntensity U n D < ∞ :=
    lt_of_le_of_lt (measure_mono subset_closure) hcompact.measure_lt_top
  exact poisson_chainHeight_aemeasurable_of_compact_cover hX D (closure D) hD hfin
    hcompact subset_closure r hr

end ParetoPeeling.HigherDim
