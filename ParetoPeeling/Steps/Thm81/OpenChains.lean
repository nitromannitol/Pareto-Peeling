import ParetoPeeling.Steps.Thm81.CellChains

/-! Measurability of open geometric configurations in Poisson clouds. -/

open Set MeasureTheory ProbabilityTheory TopologicalSpace
open scoped ENNReal

namespace ParetoPeeling.HigherDim

/-- Existence of a finite point configuration in an open subset of the
configuration space is measurable from the count specification. -/
theorem poisson_measurable_open_configuration {d n : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Set (Space d)}
    {μ : Measure (Space d)} (hX : IsPoissonPointProcess P X μ)
    (B : Set (Space d)) (hB : MeasurableSet B) (hfin : μ B < ∞)
    (O : Set (Fin n → Space d)) (hO : IsOpen O) :
    MeasurableSet {ω | ∃ x : Fin n → Space d, (∀ i, x i ∈ X ω ∩ B) ∧ x ∈ O} := by
  classical
  let ι := countableBasis (Space d)
  let test : (Fin n → ι) → Set Ω := fun V =>
    {ω | (∀ i, (X ω ∩ (B ∩ (V i).1)).Nonempty) ∧
      Set.univ.pi (fun i => (V i).1) ⊆ O}
  have htest (V : Fin n → ι) : MeasurableSet (test V) := by
    change MeasurableSet ({ω | ∀ i, (X ω ∩ (B ∩ (V i).1)).Nonempty} ∩
      {ω | Set.univ.pi (fun i => (V i).1) ⊆ O})
    refine (poisson_measurable_cell_occupancy hX (fun i => B ∩ (V i).1)
      (fun i => hB.inter (isOpen_of_mem_countableBasis (V i).2).measurableSet)
      (fun i => lt_of_le_of_lt (measure_mono inter_subset_left) hfin)).inter ?_
    by_cases h : Set.univ.pi (fun i => (V i).1) ⊆ O <;> simp [h]
  have heq : {ω | ∃ x : Fin n → Space d, (∀ i, x i ∈ X ω ∩ B) ∧ x ∈ O} =
      ⋃ V : Fin n → ι, test V := by
    ext ω
    simp only [mem_setOf_eq, mem_iUnion]
    constructor
    · rintro ⟨x, hx, hxO⟩
      obtain ⟨W, hW, hWO⟩ := isOpen_pi_iff'.mp hO x hxO
      have hV (i : Fin n) := (isBasis_countableBasis (Space d)).exists_subset_of_mem_open
        (hW i).2 (hW i).1
      choose V hVbase hxV hVW using hV
      refine ⟨fun i => ⟨V i, hVbase i⟩, ?_, ?_⟩
      · intro i
        exact ⟨x i, (hx i).1, (hx i).2, hxV i⟩
      · exact (Set.pi_mono fun i _ => hVW i).trans hWO
    · rintro ⟨V, hocc, hsub⟩
      choose x hx using hocc
      refine ⟨x, fun i => ⟨(hx i).1, (hx i).2.1⟩, hsub ?_⟩
      exact fun i _ => (hx i).2.2
  rw [heq]
  exact MeasurableSet.iUnion htest

/-- Strict chains of a fixed length form an open set of configurations. -/
theorem isOpen_strict_cone_chain {d n : ℕ} (K : Set (Space d)) :
    IsOpen {x : Fin n → Space d | ∀ i j, i < j → x j - x i ∈ interior K} := by
  have heq : {x : Fin n → Space d | ∀ i j, i < j → x j - x i ∈ interior K} =
      ⋂ i, ⋂ j, {x | i < j → x j - x i ∈ interior K} := by
    ext x
    simp
  rw [heq]
  apply isOpen_iInter_of_finite
  intro i
  apply isOpen_iInter_of_finite
  intro j
  by_cases h : i < j
  · simp only [h, true_implies]
    change IsOpen ((fun x : Fin n → Space d => x j - x i) ⁻¹' interior K)
    exact isOpen_interior.preimage ((continuous_apply j).sub (continuous_apply i))
  · simp [h]

/-- Existence of a strict cone-chain of any fixed length in a measurable
finite-intensity region is a measurable event. -/
theorem poisson_measurable_strict_cone_chain {d n : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Set (Space d)}
    {μ : Measure (Space d)} (hX : IsPoissonPointProcess P X μ)
    (B : Set (Space d)) (hB : MeasurableSet B) (hfin : μ B < ∞)
    (K : Set (Space d)) :
    MeasurableSet {ω | ∃ x : Fin n → Space d,
      (∀ i, x i ∈ X ω ∩ B) ∧ ∀ i j, i < j → x j - x i ∈ interior K} := by
  exact poisson_measurable_open_configuration hX B hB hfin _ (isOpen_strict_cone_chain K)

/-- If strict chains realize the ordinary chain length almost surely, the
ordinary chain length is almost everywhere strongly measurable. -/
theorem poisson_chain_aestronglyMeasurable_of_strict {d : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Set (Space d)}
    {μ : Measure (Space d)} (hX : IsPoissonPointProcess P X μ)
    (B : Set (Space d)) (hB : MeasurableSet B) (hfin : μ B < ∞)
    (K : Set (Space d))
    (hstrict : ∀ n : ℕ, {ω | n ≤ (coneLongestChain K (X ω ∩ B)).toNat} =ᵐ[P]
      {ω | ∃ x : Fin n → Space d,
        (∀ i, x i ∈ X ω ∩ B) ∧ ∀ i j, i < j → x j - x i ∈ interior K}) :
    AEStronglyMeasurable (fun ω => ((coneLongestChain K (X ω ∩ B)).toNat : ℝ)) P := by
  have hm : AEMeasurable (fun ω => (coneLongestChain K (X ω ∩ B)).toNat) P := by
    apply nat_aemeasurable_of_upper_tail_events
    intro n
    exact (poisson_measurable_strict_cone_chain (n := n) hX B hB hfin K).nullMeasurableSet.congr
      (hstrict n).symm
  exact (Measurable.of_discrete.comp_aemeasurable hm).aestronglyMeasurable

end ParetoPeeling.HigherDim
