import ParetoPeeling.Steps.Sec3.IndependentSampleReindex
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Logic.Equiv.Fintype
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-! # Chronological ordering of sampled events

A finite tuple of event times determines a measurable permutation, with
index order resolving ties. It extends to a permutation of all indices.
-/

open MeasureTheory
namespace ParetoPeeling

/-- A tuple's sorting permutation, extended by the identity past its length. -/
noncomputable def chronologicalSampleOrder (n : ℕ) (t : ℕ → ℝ) : Equiv.Perm ℕ :=
  (Tuple.sort (fun i : Fin n => t i)).viaFintypeEmbedding ⟨Fin.val, Fin.val_injective⟩

/-- Sorting puts the first `n` event times in nondecreasing order. -/
theorem monotone_chronologicalSampleOrder (n : ℕ) (t : ℕ → ℝ) :
    Monotone (fun i : Fin n => t (chronologicalSampleOrder n t i)) := by
  intro i j hij
  let e : Fin n ↪ ℕ := ⟨Fin.val, Fin.val_injective⟩
  change t ((Tuple.sort (fun i : Fin n => t i)).viaFintypeEmbedding e (e i)) ≤
    t ((Tuple.sort (fun i : Fin n => t i)).viaFintypeEmbedding e (e j))
  rw [Equiv.Perm.viaFintypeEmbedding_apply_image, Equiv.Perm.viaFintypeEmbedding_apply_image]
  exact Tuple.monotone_sort (fun i : Fin n => t i) hij

/-- Sorting is a measurable function into the discrete finite permutation type. -/
theorem measurable_tuple_sort (n : ℕ) :
    @Measurable (ℕ → ℝ) (Equiv.Perm (Fin n)) _ ⊤
      (fun t => Tuple.sort (fun i : Fin n => t i)) := by
  letI : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤
  apply measurable_to_countable'
  intro σ
  have hmono : MeasurableSet {t : ℕ → ℝ |
      Monotone ((fun i : Fin n => t i) ∘ σ)} := by
    have hs : {t : ℕ → ℝ | Monotone ((fun i : Fin n => t i) ∘ σ)} =
        ⋂ i : Fin n, ⋂ j : Fin n, {t | i ≤ j → t (σ i) ≤ t (σ j)} := by
      ext t
      simp only [Set.mem_setOf_eq, Set.mem_iInter, Monotone, Function.comp_apply]
    rw [hs]
    apply MeasurableSet.iInter
    intro i
    apply MeasurableSet.iInter
    intro j
    by_cases hij : i ≤ j
    · simpa only [hij, true_implies] using
        (measurableSet_le (measurable_pi_apply (σ i : ℕ)) (measurable_pi_apply (σ j : ℕ)))
    · simp only [hij, false_implies, Set.setOf_true]
      exact MeasurableSet.univ
  have htie : MeasurableSet {t : ℕ → ℝ |
      ∀ i j : Fin n, i < j → t (σ i) = t (σ j) → σ i < σ j} := by
    have hs : {t : ℕ → ℝ | ∀ i j : Fin n, i < j → t (σ i) = t (σ j) → σ i < σ j} =
        ⋂ i : Fin n, ⋂ j : Fin n, {t | i < j → t (σ i) = t (σ j) → σ i < σ j} := by
      ext t
      simp only [Set.mem_setOf_eq, Set.mem_iInter]
    rw [hs]
    apply MeasurableSet.iInter
    intro i
    apply MeasurableSet.iInter
    intro j
    by_cases hij : i < j
    · by_cases hs : σ i < σ j
      · simp only [hij, hs, implies_true, Set.setOf_true]
        exact MeasurableSet.univ
      · have hne : MeasurableSet {t : ℕ → ℝ | t (σ i) ≠ t (σ j)} :=
          (measurableSet_eq_fun (measurable_pi_apply (σ i : ℕ))
            (measurable_pi_apply (σ j : ℕ))).compl
        simpa only [hij, hs, true_implies, imp_false] using hne
    · simp only [hij, false_implies, Set.setOf_true]
      exact MeasurableSet.univ
  have heq : (fun t : ℕ → ℝ => Tuple.sort (fun i : Fin n => t i)) ⁻¹' {σ} =
      {t | Monotone ((fun i : Fin n => t i) ∘ σ)} ∩
        {t | ∀ i j : Fin n, i < j → t (σ i) = t (σ j) → σ i < σ j} := by
    ext t
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_setOf_eq]
    rw [eq_comm, Tuple.eq_sort_iff]
  rw [heq]
  exact hmono.inter htie

/-- Each index in the chronological ordering is measurable in the event times. -/
theorem measurable_chronologicalSampleOrder (n i : ℕ) :
    Measurable (fun t : ℕ → ℝ => chronologicalSampleOrder n t i) := by
  letI : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤
  haveI : MeasurableSingletonClass (Equiv.Perm (Fin n)) := ⟨fun _ => trivial⟩
  exact (measurable_of_countable (fun σ : Equiv.Perm (Fin n) =>
    σ.viaFintypeEmbedding ⟨Fin.val, Fin.val_injective⟩ i)).comp (measurable_tuple_sort n)

/-- Ordering iid event data by independent event times leaves their joint law
with the event count and times unchanged. -/
theorem prod_infinitePi_map_chronologicalSampleOrder
    {α : Type*} [MeasurableSpace α] (μ : Measure (ℕ × (ℕ → ℝ)))
    [IsProbabilityMeasure μ] (ν : Measure α) [IsProbabilityMeasure ν] :
    (μ.prod (Measure.infinitePi fun _ : ℕ => ν)).map
      (fun p => (p.1, fun i => p.2 (chronologicalSampleOrder p.1.1 p.1.2 i))) =
        μ.prod (Measure.infinitePi fun _ : ℕ => ν) := by
  apply prod_infinitePi_map_reindex μ ν (fun p i => chronologicalSampleOrder p.1 p.2 i)
  · intro i
    apply measurable_from_prod_countable_right
    intro n
    exact measurable_chronologicalSampleOrder n i
  · intro p
    exact (chronologicalSampleOrder p.1 p.2).injective

end ParetoPeeling
