import ParetoPeeling.Steps.Sec3.FinitePointMembership

/-! # Measurable order of finite configurations

Inclusion of finite real configurations is measurable. Almost surely nested
random configurations admit measurable versions nested everywhere.
-/

open Set MeasureTheory ProbabilityTheory Filter
namespace ParetoPeeling

/-- Inclusion of two finite real configurations is a measurable relation. -/
theorem FinitePointConfiguration.measurableSet_subset :
    MeasurableSet {p : FinitePointConfiguration ℝ × FinitePointConfiguration ℝ | p.1.points ⊆ p.2.points} := by
  have heq : {p : FinitePointConfiguration ℝ × FinitePointConfiguration ℝ | p.1.points ⊆ p.2.points} =
      ⋂ n : ℕ, {p | ((FinitePointConfiguration.sink^[n]) p.1).points.Nonempty →
        ((FinitePointConfiguration.sink^[n]) p.1).first ∈ p.2.points} := by
    ext p
    simp only [mem_setOf_eq, mem_iInter]
    constructor
    · intro h n hn
      apply h
      apply FinitePointConfiguration.sink_iterate_subset p.1 n
      simp [FinitePointConfiguration.first, hn, Finset.min'_mem]
    · intro h x hx
      obtain ⟨n, hn, he⟩ := FinitePointConfiguration.exists_sink_iterate_first p.1 x hx
      rw [← he]
      exact h n hn
  rw [heq]
  apply MeasurableSet.iInter
  intro n
  have hm : Measurable (fun p : FinitePointConfiguration ℝ × FinitePointConfiguration ℝ =>
      (FinitePointConfiguration.sink^[n]) p.1) :=
    (FinitePointConfiguration.measurable_sink.iterate n).comp measurable_fst
  have hactive : MeasurableSet {p : FinitePointConfiguration ℝ × FinitePointConfiguration ℝ |
      ((FinitePointConfiguration.sink^[n]) p.1).points.Nonempty} :=
    hm FinitePointConfiguration.measurableSet_nonempty
  have hmem : MeasurableSet {p : FinitePointConfiguration ℝ × FinitePointConfiguration ℝ |
      ((FinitePointConfiguration.sink^[n]) p.1).first ∈ p.2.points} := by
    have hp : Measurable (fun p : FinitePointConfiguration ℝ × FinitePointConfiguration ℝ =>
        (p.2, ((FinitePointConfiguration.sink^[n]) p.1).first)) :=
      measurable_snd.prodMk (FinitePointConfiguration.measurable_first.comp hm)
    exact hp FinitePointConfiguration.measurableSet_mem
  convert hactive.compl.union hmem using 1
  ext p
  simp only [mem_setOf_eq, mem_union, mem_compl_iff, imp_iff_not_or]

/-- Measurable configurations nested almost surely have a measurable
modification of the lower configuration that is nested everywhere. -/
theorem FinitePointConfiguration.exists_measurable_nested_modification
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (A B : Ω → FinitePointConfiguration ℝ) (hA : Measurable A) (hB : Measurable B)
    (hAB : ∀ᵐ ω ∂P, (A ω).points ⊆ (B ω).points) :
    ∃ A' : Ω → FinitePointConfiguration ℝ, Measurable A' ∧ A' =ᵐ[P] A ∧
      ∀ ω, (A' ω).points ⊆ (B ω).points := by
  let S : Set Ω := {ω | (A ω).points ⊆ (B ω).points}
  have hS : MeasurableSet S := (hA.prodMk hB) FinitePointConfiguration.measurableSet_subset
  let A' : Ω → FinitePointConfiguration ℝ := fun ω => if ω ∈ S then A ω else ⟨∅⟩
  have hA' : Measurable A' := Measurable.ite hS hA measurable_const
  refine ⟨A', hA', ?_, ?_⟩
  · filter_upwards [hAB] with ω hω
    simp [A', S, hω]
  · intro ω
    by_cases hω : ω ∈ S
    · have hs : (A ω).points ⊆ (B ω).points := hω
      simpa only [A', if_pos hω] using hs
    · simp [A', hω]

end ParetoPeeling
