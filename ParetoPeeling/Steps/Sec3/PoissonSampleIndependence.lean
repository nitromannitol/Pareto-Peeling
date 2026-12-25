import ParetoPeeling.Steps.Sec3.PoissonSampleExchangeability
import Mathlib.Probability.Independence.InfinitePi

open MeasureTheory ProbabilityTheory

/-! # Independence of a fresh sample

In an i.i.d. sequence, the next point is independent of the set formed by
all earlier points.
-/

namespace ParetoPeeling

variable {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
variable (ν : Measure α) [IsProbabilityMeasure ν]


/-- The set of the first finitely many samples is measurable. -/
theorem measurable_sampleFinset (n : ℕ) : Measurable (fun Y : ℕ → α => sampleFinset Y n) := by
  classical
  apply measurable_finset_iff.mpr
  intro a
  apply measurableSet_setOf.mp
  have heq : {Y : ℕ → α | a ∈ sampleFinset Y n} =
      ⋃ i ∈ Finset.range n, {Y : ℕ → α | Y i = a} := by
    ext Y
    simp [sampleFinset, eq_comm]
  rw [heq]
  refine Finset.measurableSet_biUnion _ fun i _ => ?_
  change MeasurableSet ((fun Y : ℕ → α => Y i) ⁻¹' ({a} : Set α))
  exact (measurable_pi_apply i) (measurableSet_singleton a)


/-- A fresh sample is independent of the unordered set of earlier samples. -/
theorem indepFun_sampleFinset (n : ℕ) : IndepFun (fun Y : ℕ → α => Y n)
    (fun Y => sampleFinset Y n) (Measure.infinitePi fun _ : ℕ => ν) := by
  classical
  let S : Finset ℕ := {n}
  let T : Finset ℕ := Finset.range n
  have hdis : Disjoint S T := by
    simp [S, T]
  have hiid : iIndepFun (fun i (Y : ℕ → α) => Y i)
      (Measure.infinitePi fun _ : ℕ => ν) :=
    iIndepFun_infinitePi (fun _ => measurable_id)
  have hind := hiid.indepFun_finset S T hdis (fun i => measurable_pi_apply i)
  let a : S := ⟨n, by simp [S]⟩
  let f : (S → α) → α := fun Y => Y a
  let g : (T → α) → Finset α := fun Y => Finset.univ.image Y
  have hf : Measurable f := measurable_pi_apply a
  have hg : Measurable g := by
    apply measurable_finset_iff.mpr
    intro b
    apply measurableSet_setOf.mp
    have heq : {Y : T → α | b ∈ g Y} = ⋃ i : T, {Y : T → α | Y i = b} := by
      ext Y
      simp [g, eq_comm]
    rw [heq]
    apply MeasurableSet.iUnion
    intro i
    change MeasurableSet ((fun Y : T → α => Y i) ⁻¹' ({b} : Set α))
    exact (measurable_pi_apply i) (measurableSet_singleton b)
  have h := hind.comp hf hg
  have hfg : (fun Y : ℕ → α => g (fun i : T => Y i)) =
      (fun Y => sampleFinset Y n) := by
    funext Y
    ext b
    simp [g, T, sampleFinset, eq_comm]
  simpa only [Function.comp_def, f, a, hfg] using h

end ParetoPeeling
