import ParetoPeeling.Steps.Sec3.FiniteConfigurationLawExt
import Mathlib.Probability.Independence.Basic

/-! # Independence of finite point configurations

Independence of all finite joint count events determines independence of
finite point configurations.
-/

open Set MeasureTheory ProbabilityTheory
namespace ParetoPeeling

/-- Events imposing finitely many measurable count constraints. -/
def FinitePointConfiguration.countConstraintEvents {α : Type*} [MeasurableSpace α] :
    Set (Set (FinitePointConfiguration α)) :=
  {S | ∃ conditions : List (Set α × ℕ), (∀ p ∈ conditions, MeasurableSet p.1) ∧
    S = countConstraints conditions}

/-- Finite measurable count constraints form a pi-system. -/
theorem FinitePointConfiguration.isPiSystem_countConstraintEvents {α : Type*} [MeasurableSpace α] :
    IsPiSystem (countConstraintEvents (α := α)) := by
  intro s hs t ht hnonempty
  obtain ⟨a, ha, rfl⟩ := hs
  obtain ⟨b, hb, rfl⟩ := ht
  refine ⟨a ++ b, ?_, (countConstraints_append a b).symm⟩
  intro p hp
  rcases List.mem_append.mp hp with hp | hp
  · exact ha p hp
  · exact hb p hp

/-- Finite measurable count constraints generate the configuration sigma-algebra. -/
theorem FinitePointConfiguration.generateFrom_countConstraintEvents {α : Type*} [MeasurableSpace α] :
    (inferInstance : MeasurableSpace (FinitePointConfiguration α)) =
      MeasurableSpace.generateFrom countConstraintEvents := by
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

/-- Measurable finite configurations are independent if every pair of finite
count-constraint events is independent. -/
theorem FinitePointConfiguration.indepFun_of_countConstraints
    {Ω α β : Type*} [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Ω → FinitePointConfiguration α) (G : Ω → FinitePointConfiguration β)
    (hF : Measurable F) (hG : Measurable G)
    (h : ∀ (a : List (Set α × ℕ)) (b : List (Set β × ℕ)),
      (∀ p ∈ a, MeasurableSet p.1) → (∀ p ∈ b, MeasurableSet p.1) →
      P (F ⁻¹' countConstraints a ∩ G ⁻¹' countConstraints b) =
        P (F ⁻¹' countConstraints a) * P (G ⁻¹' countConstraints b)) : IndepFun F G P := by
  let C := countConstraintEvents (α := α)
  let D := countConstraintEvents (α := β)
  let πF := {s : Set Ω | ∃ t ∈ C, F ⁻¹' t = s}
  let πG := {s : Set Ω | ∃ t ∈ D, G ⁻¹' t = s}
  have hπF : IsPiSystem πF := isPiSystem_countConstraintEvents.comap F
  have hπG : IsPiSystem πG := isPiSystem_countConstraintEvents.comap G
  have hgenF : (inferInstance : MeasurableSpace (FinitePointConfiguration α)).comap F =
      MeasurableSpace.generateFrom πF := by
    rw [generateFrom_countConstraintEvents, MeasurableSpace.comap_generateFrom]
    rfl
  have hgenG : (inferInstance : MeasurableSpace (FinitePointConfiguration β)).comap G =
      MeasurableSpace.generateFrom πG := by
    rw [generateFrom_countConstraintEvents, MeasurableSpace.comap_generateFrom]
    rfl
  change Indep ((inferInstance : MeasurableSpace (FinitePointConfiguration α)).comap F)
    ((inferInstance : MeasurableSpace (FinitePointConfiguration β)).comap G) P
  refine IndepSets.indep hF.comap_le hG.comap_le hπF hπG hgenF hgenG ?_
  rintro - - ⟨-, ⟨a, ha, rfl⟩, rfl⟩ ⟨-, ⟨b, hb, rfl⟩, rfl⟩
  filter_upwards [] with ω
  exact h a b ha hb

/-- Measurable finite configurations are independent if every pair of
finite count vectors is independent. -/
theorem FinitePointConfiguration.indepFun_of_countVectors
    {Ω α β : Type*} [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Ω → FinitePointConfiguration α) (G : Ω → FinitePointConfiguration β)
    (hF : Measurable F) (hG : Measurable G)
    (h : ∀ (k m : ℕ) (B : Fin k → Set α) (C : Fin m → Set β),
      (∀ i, MeasurableSet (B i)) → (∀ j, MeasurableSet (C j)) →
      IndepFun (fun ω i => (F ω).count (B i)) (fun ω j => (G ω).count (C j)) P) :
    IndepFun F G P := by
  apply indepFun_of_countConstraints P F G hF hG
  intro a b ha hb
  let B : Fin a.length → Set α := fun i => (a.get i).1
  let C : Fin b.length → Set β := fun j => (b.get j).1
  let n : Fin a.length → ℕ := fun i => (a.get i).2
  let q : Fin b.length → ℕ := fun j => (b.get j).2
  have hB : ∀ i, MeasurableSet (B i) := fun i => ha (a.get i) (List.get_mem _ _)
  have hC : ∀ j, MeasurableSet (C j) := fun j => hb (b.get j) (List.get_mem _ _)
  have heventF : F ⁻¹' countConstraints a = (fun ω i => (F ω).count (B i)) ⁻¹' {n} := by
    ext ω
    simp only [countConstraints, Set.mem_preimage, Set.mem_setOf_eq, Set.mem_singleton_iff]
    rw [List.forall_mem_iff_get, funext_iff]
  have heventG : G ⁻¹' countConstraints b = (fun ω j => (G ω).count (C j)) ⁻¹' {q} := by
    ext ω
    simp only [countConstraints, Set.mem_preimage, Set.mem_setOf_eq, Set.mem_singleton_iff]
    rw [List.forall_mem_iff_get, funext_iff]
  rw [heventF, heventG]
  exact (h a.length b.length B C hB hC).measure_inter_preimage_eq_mul {n} {q}
    (measurableSet_singleton n) (measurableSet_singleton q)


end ParetoPeeling
