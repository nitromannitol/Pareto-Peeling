import ParetoPeeling.Steps.Thm81.Stationarity

/-! Countable limits of finite-cell events for homogeneous Poisson clouds. -/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace ParetoPeeling.HigherDim

/-- An increasing union of finite-cell tests is measurable and has the same
probability for any two Poisson clouds with the same intensity.  The cells may
change between successive tests. -/
theorem poisson_increasing_cell_events {d : ℕ} {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'}
    [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    {X : Ω → Set (Space d)} {Y : Ω' → Set (Space d)} {μ : Measure (Space d)}
    (hX : IsPoissonPointProcess P X μ) (hY : IsPoissonPointProcess P' Y μ)
    (k : ℕ → ℕ) (B : ∀ n, Fin (k n) → Set (Space d))
    (hB : ∀ n i, MeasurableSet (B n i))
    (hfin : ∀ n i, μ (B n i) < ∞)
    (hdisj : ∀ n, Pairwise (Function.onFun Disjoint (B n)))
    (U : ∀ n, Set (Fin (k n) → ℕ∞)) (hU : ∀ n, MeasurableSet (U n))
    (hmonoX : Monotone fun n => {ω | (fun i => (X ω ∩ B n i).encard) ∈ U n})
    (hmonoY : Monotone fun n => {ω | (fun i => (Y ω ∩ B n i).encard) ∈ U n}) :
    MeasurableSet (⋃ n, {ω | (fun i => (X ω ∩ B n i).encard) ∈ U n}) ∧
    MeasurableSet (⋃ n, {ω | (fun i => (Y ω ∩ B n i).encard) ∈ U n}) ∧
    P (⋃ n, {ω | (fun i => (X ω ∩ B n i).encard) ∈ U n}) =
      P' (⋃ n, {ω | (fun i => (Y ω ∩ B n i).encard) ∈ U n}) := by
  have hmX (n : ℕ) : Measurable (fun ω i => (X ω ∩ B n i).encard) :=
    measurable_pi_lambda _ (fun i => hX.measurable_encard_inter _ (hB n i) (hfin n i))
  have hmY (n : ℕ) : Measurable (fun ω i => (Y ω ∩ B n i).encard) :=
    measurable_pi_lambda _ (fun i => hY.measurable_encard_inter _ (hB n i) (hfin n i))
  refine ⟨MeasurableSet.iUnion (fun n => (hU n).preimage (hmX n)),
    MeasurableSet.iUnion (fun n => (hU n).preimage (hmY n)), ?_⟩
  rw [hmonoX.measure_iUnion, hmonoY.measure_iUnion]
  congr 1
  funext n
  exact poisson_joint_count_event_eq hX hY (B n) (hB n) (hfin n) (hdisj n) (U n) (hU n)

/-- Equal measurable upper-tail events determine the laws of nonnegative
integer-valued statistics. -/
theorem nat_law_eq_of_upper_tail_events {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'}
    [IsProbabilityMeasure P] [IsProbabilityMeasure P'] (f : Ω → ℕ) (g : Ω' → ℕ)
    (hf : ∀ n, MeasurableSet {ω | n ≤ f ω})
    (hg : ∀ n, MeasurableSet {ω | n ≤ g ω})
    (hprob : ∀ n, P {ω | n ≤ f ω} = P' {ω | n ≤ g ω}) :
    Measurable f ∧ Measurable g ∧ P.map f = P'.map g := by
  have hmf : Measurable f := measurable_of_Ici hf
  have hmg : Measurable g := measurable_of_Ici hg
  refine ⟨hmf, hmg, ?_⟩
  apply Measure.ext_of_Ici
  intro n
  rw [Measure.map_apply hmf measurableSet_Ici, Measure.map_apply hmg measurableSet_Ici]
  exact hprob n

/-- Null measurable upper-tail events give an almost everywhere measurable
integer-valued statistic. -/
theorem nat_aemeasurable_of_upper_tail_events {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (f : Ω → ℕ)
    (hf : ∀ n, NullMeasurableSet {ω | n ≤ f ω} P) : AEMeasurable f P := by
  apply NullMeasurable.aemeasurable
  change @Measurable (NullMeasurableSpace Ω P) ℕ _ _ f
  exact measurable_of_Ici hf

/-- Equal null measurable upper-tail events determine the laws of two
integer-valued statistics. -/
theorem nat_ae_law_eq_of_upper_tail_events {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'}
    [IsProbabilityMeasure P] [IsProbabilityMeasure P'] (f : Ω → ℕ) (g : Ω' → ℕ)
    (hf : ∀ n, NullMeasurableSet {ω | n ≤ f ω} P)
    (hg : ∀ n, NullMeasurableSet {ω | n ≤ g ω} P')
    (hprob : ∀ n, P {ω | n ≤ f ω} = P' {ω | n ≤ g ω}) :
    AEMeasurable f P ∧ AEMeasurable g P' ∧ P.map f = P'.map g := by
  have hmf := nat_aemeasurable_of_upper_tail_events f hf
  have hmg := nat_aemeasurable_of_upper_tail_events g hg
  refine ⟨hmf, hmg, ?_⟩
  apply Measure.ext_of_Ici
  intro n
  rw [Measure.map_apply_of_aemeasurable hmf measurableSet_Ici,
    Measure.map_apply_of_aemeasurable hmg measurableSet_Ici]
  exact hprob n

/-- If all upper tails of two integer-valued statistics are represented by
the same increasing finite-cell tests, the statistics are measurable and
have the same law. -/
theorem poisson_nat_law_of_cell_tests {d : ℕ} {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'}
    [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    {X : Ω → Set (Space d)} {Y : Ω' → Set (Space d)} {μ : Measure (Space d)}
    (hX : IsPoissonPointProcess P X μ) (hY : IsPoissonPointProcess P' Y μ)
    (f : Ω → ℕ) (g : Ω' → ℕ)
    (k : ℕ → ℕ → ℕ) (B : ∀ m n, Fin (k m n) → Set (Space d))
    (hB : ∀ m n i, MeasurableSet (B m n i))
    (hfin : ∀ m n i, μ (B m n i) < ∞)
    (hdisj : ∀ m n, Pairwise (Function.onFun Disjoint (B m n)))
    (U : ∀ m n, Set (Fin (k m n) → ℕ∞))
    (hU : ∀ m n, MeasurableSet (U m n))
    (hmonoX : ∀ m, Monotone fun n =>
      {ω | (fun i => (X ω ∩ B m n i).encard) ∈ U m n})
    (hmonoY : ∀ m, Monotone fun n =>
      {ω | (fun i => (Y ω ∩ B m n i).encard) ∈ U m n})
    (hrepX : ∀ m, {ω | m ≤ f ω} =
      ⋃ n, {ω | (fun i => (X ω ∩ B m n i).encard) ∈ U m n})
    (hrepY : ∀ m, {ω | m ≤ g ω} =
      ⋃ n, {ω | (fun i => (Y ω ∩ B m n i).encard) ∈ U m n}) :
    Measurable f ∧ Measurable g ∧ P.map f = P'.map g := by
  have htest (m : ℕ) := poisson_increasing_cell_events hX hY (k m) (B m)
    (hB m) (hfin m) (hdisj m) (U m) (hU m) (hmonoX m) (hmonoY m)
  apply nat_law_eq_of_upper_tail_events f g
  · intro m
    rw [hrepX m]
    exact (htest m).1
  · intro m
    rw [hrepY m]
    exact (htest m).2.1
  · intro m
    rw [hrepX m, hrepY m]
    exact (htest m).2.2

/-- Almost-sure representations by the same increasing finite-cell tests
give almost-everywhere measurability and equality in law. -/
theorem poisson_nat_ae_law_of_cell_tests {d : ℕ} {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'}
    [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    {X : Ω → Set (Space d)} {Y : Ω' → Set (Space d)} {μ : Measure (Space d)}
    (hX : IsPoissonPointProcess P X μ) (hY : IsPoissonPointProcess P' Y μ)
    (f : Ω → ℕ) (g : Ω' → ℕ)
    (k : ℕ → ℕ → ℕ) (B : ∀ m n, Fin (k m n) → Set (Space d))
    (hB : ∀ m n i, MeasurableSet (B m n i))
    (hfin : ∀ m n i, μ (B m n i) < ∞)
    (hdisj : ∀ m n, Pairwise (Function.onFun Disjoint (B m n)))
    (U : ∀ m n, Set (Fin (k m n) → ℕ∞))
    (hU : ∀ m n, MeasurableSet (U m n))
    (hmonoX : ∀ m, Monotone fun n =>
      {ω | (fun i => (X ω ∩ B m n i).encard) ∈ U m n})
    (hmonoY : ∀ m, Monotone fun n =>
      {ω | (fun i => (Y ω ∩ B m n i).encard) ∈ U m n})
    (hrepX : ∀ m, {ω | m ≤ f ω} =ᵐ[P]
      ⋃ n, {ω | (fun i => (X ω ∩ B m n i).encard) ∈ U m n})
    (hrepY : ∀ m, {ω | m ≤ g ω} =ᵐ[P']
      ⋃ n, {ω | (fun i => (Y ω ∩ B m n i).encard) ∈ U m n}) :
    AEMeasurable f P ∧ AEMeasurable g P' ∧ P.map f = P'.map g := by
  have htest (m : ℕ) := poisson_increasing_cell_events hX hY (k m) (B m)
    (hB m) (hfin m) (hdisj m) (U m) (hU m) (hmonoX m) (hmonoY m)
  apply nat_ae_law_eq_of_upper_tail_events f g
  · intro m
    exact (htest m).1.nullMeasurableSet.congr (hrepX m).symm
  · intro m
    exact (htest m).2.1.nullMeasurableSet.congr (hrepY m).symm
  · intro m
    calc
      P {ω | m ≤ f ω} = P (⋃ n, {ω | (fun i => (X ω ∩ B m n i).encard) ∈ U m n}) :=
        measure_congr (hrepX m)
      _ = P' (⋃ n, {ω | (fun i => (Y ω ∩ B m n i).encard) ∈ U m n}) := (htest m).2.2
      _ = P' {ω | m ≤ g ω} := (measure_congr (hrepY m)).symm

end ParetoPeeling.HigherDim
