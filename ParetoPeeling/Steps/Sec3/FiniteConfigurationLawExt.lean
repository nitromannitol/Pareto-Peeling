import ParetoPeeling.Steps.Sec3.FinitePointConfiguration
import Mathlib.MeasureTheory.Measure.Restrict

/-! # Finite configuration law from joint counts

A probability law on finite configurations is determined by all finite
joint count events on measurable sets.
-/

open Set MeasureTheory
namespace ParetoPeeling

/-- A finite list of requirements on the counts of a point configuration. -/
def FinitePointConfiguration.countConstraints {α : Type*}
    (conditions : List (Set α × ℕ)) : Set (FinitePointConfiguration α) :=
  {A | ∀ p ∈ conditions, A.count p.1 = p.2}

/-- Count constraints for concatenated lists form the intersection of the
corresponding events. -/
theorem FinitePointConfiguration.countConstraints_append {α : Type*}
    (a b : List (Set α × ℕ)) :
    countConstraints (a ++ b) = countConstraints a ∩ countConstraints b := by
  ext A
  simp only [countConstraints, Set.mem_setOf_eq, Set.mem_inter_iff, List.mem_append]
  constructor
  · intro h
    exact ⟨fun p hp => h p (Or.inl hp), fun p hp => h p (Or.inr hp)⟩
  · rintro ⟨ha, hb⟩ p (hp | hp)
    · exact ha p hp
    · exact hb p hp

/-- Measurable count constraints define a measurable event. -/
theorem FinitePointConfiguration.measurableSet_countConstraints {α : Type*} [MeasurableSpace α]
    (conditions : List (Set α × ℕ)) (h : ∀ p ∈ conditions, MeasurableSet p.1) :
    MeasurableSet (countConstraints conditions) := by
  induction conditions with
  | nil => simp [countConstraints]
  | cons p ps ih =>
    have hp : MeasurableSet p.1 := h p (by simp)
    have hs : ∀ q ∈ ps, MeasurableSet q.1 := fun q hq => h q (by simp [hq])
    have heq : countConstraints (p :: ps) = {A : FinitePointConfiguration α | A.count p.1 = p.2} ∩
        countConstraints ps := by
      ext A
      simp [countConstraints]
    rw [heq]
    exact ((measurable_count hp) (measurableSet_singleton p.2)).inter (ih hs)

/-- Probability laws of finite configurations agree if they agree on all
finite lists of measurable count constraints. -/
theorem FinitePointConfiguration.measure_ext_of_countConstraints {α : Type*} [MeasurableSpace α]
    (μ ν : Measure (FinitePointConfiguration α)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : ∀ conditions : List (Set α × ℕ), (∀ p ∈ conditions, MeasurableSet p.1) →
      μ (countConstraints conditions) = ν (countConstraints conditions)) : μ = ν := by
  classical
  let C : Set (Set (FinitePointConfiguration α)) :=
    {S | ∃ conditions : List (Set α × ℕ), (∀ p ∈ conditions, MeasurableSet p.1) ∧
      S = countConstraints conditions}
  have hC : IsPiSystem C := by
    intro s hs t ht hnonempty
    change ∃ conditions : List (Set α × ℕ), (∀ p ∈ conditions, MeasurableSet p.1) ∧
      s = countConstraints conditions at hs
    change ∃ conditions : List (Set α × ℕ), (∀ p ∈ conditions, MeasurableSet p.1) ∧
      t = countConstraints conditions at ht
    obtain ⟨a, ha, rfl⟩ := hs
    obtain ⟨b, hb, rfl⟩ := ht
    refine ⟨a ++ b, ?_, (countConstraints_append a b).symm⟩
    intro p hp
    rcases List.mem_append.mp hp with hp | hp
    · exact ha p hp
    · exact hb p hp
  have hgen : (inferInstance : MeasurableSpace (FinitePointConfiguration α)) =
      MeasurableSpace.generateFrom C := by
    change MeasurableSpace.generateFrom (FinitePointConfiguration.generators : Set (Set (FinitePointConfiguration α))) = _
    apply le_antisymm
    · apply MeasurableSpace.generateFrom_le
      intro s hs
      obtain ⟨B, hB, n, rfl⟩ := hs
      apply MeasurableSpace.measurableSet_generateFrom
      refine ⟨[(B, n)], ?_, ?_⟩
      · intro p hp
        simp only [List.mem_singleton] at hp
        subst p
        exact hB
      · ext A
        simp [countConstraints]
    · apply MeasurableSpace.generateFrom_le
      intro s hs
      obtain ⟨conditions, hcond, rfl⟩ := hs
      exact measurableSet_countConstraints conditions hcond
  apply Measure.ext_of_generateFrom_of_iUnion C (fun _ : ℕ => Set.univ) hgen hC
  · ext x
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    exact ⟨0, trivial⟩
  · intro i
    refine ⟨[], by simp, ?_⟩
    ext A
    simp [countConstraints]
  · intro i
    exact measure_ne_top μ _
  · intro s hs
    obtain ⟨conditions, hcond, rfl⟩ := hs
    exact h conditions hcond

/-- Probability laws agree when every finite vector of measurable-set counts
has the same law. -/
theorem FinitePointConfiguration.measure_ext_of_countVectors {α : Type*} [MeasurableSpace α]
    (μ ν : Measure (FinitePointConfiguration α)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : ∀ (k : ℕ) (B : Fin k → Set α), (∀ i, MeasurableSet (B i)) →
      μ.map (fun A i => A.count (B i)) = ν.map (fun A i => A.count (B i))) : μ = ν := by
  classical
  apply measure_ext_of_countConstraints μ ν
  intro conditions hcond
  let B : Fin conditions.length → Set α := fun i => (conditions.get i).1
  let n : Fin conditions.length → ℕ := fun i => (conditions.get i).2
  let F : FinitePointConfiguration α → (Fin conditions.length → ℕ) := fun A i => A.count (B i)
  have hB : ∀ i, MeasurableSet (B i) := fun i => hcond (conditions.get i) (List.get_mem _ _)
  have hF : Measurable F := measurable_pi_lambda _ fun i => measurable_count (hB i)
  have hevent : countConstraints conditions = F ⁻¹' {n} := by
    ext A
    simp only [countConstraints, Set.mem_setOf_eq, Set.mem_preimage, Set.mem_singleton_iff]
    rw [List.forall_mem_iff_get, funext_iff]
  rw [hevent, ← Measure.map_apply hF (measurableSet_singleton n), h conditions.length B hB,
    Measure.map_apply hF (measurableSet_singleton n)]

end ParetoPeeling
