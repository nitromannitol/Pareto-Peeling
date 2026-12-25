import ParetoPeeling.Steps.Sec3.HammersleySinkMeasurable

/-! # Measurable membership in a finite configuration

Repeatedly removing the leftmost point enumerates a finite configuration.
This makes membership of a varying point jointly measurable.
-/

open MeasureTheory ProbabilityTheory Set
namespace ParetoPeeling

/-- Every point eventually becomes leftmost under repeated sink operations. -/
theorem FinitePointConfiguration.exists_sink_iterate_first (A : FinitePointConfiguration ℝ) (x : ℝ) (hx : x ∈ A.points) :
    ∃ n : ℕ, ((FinitePointConfiguration.sink^[n]) A).points.Nonempty ∧
      ((FinitePointConfiguration.sink^[n]) A).first = x := by
  classical
  induction hcard : A.points.card using Nat.strong_induction_on generalizing A with
  | h n ih =>
    have hA : A.points.Nonempty := ⟨x, hx⟩
    by_cases heq : A.points.min' hA = x
    · refine ⟨0, ?_, ?_⟩
      · simpa using hA
      · simpa [FinitePointConfiguration.first, hA] using heq
    · let A' := A.sink
      have hx' : x ∈ A'.points := by
        change x ∈ hammersleySink A.points
        simp [hammersleySink, hA, hx, Ne.symm heq]
      have hless : A'.points.card < n := by
        have hm := Finset.min'_mem A.points hA
        have hn : 0 < A.points.card := Finset.card_pos.mpr hA
        change (hammersleySink A.points).card < n
        simp only [hammersleySink, dif_pos hA, Finset.card_erase_of_mem hm]
        omega
      obtain ⟨k, hk1, hk2⟩ := ih A'.points.card hless A' hx' rfl
      refine ⟨k + 1, ?_, ?_⟩
      · simpa [Function.iterate_succ_apply, A'] using hk1
      · simpa [Function.iterate_succ_apply, A'] using hk2


/-- Repeated sink operations only remove points. -/
theorem FinitePointConfiguration.sink_iterate_subset (A : FinitePointConfiguration ℝ) (n : ℕ) :
    ((FinitePointConfiguration.sink^[n]) A).points ⊆ A.points := by
  induction n with
  | zero => exact Finset.Subset.rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact (hammersleySink_subset _).trans ih

/-- Membership is jointly measurable in the configuration and point. -/
theorem FinitePointConfiguration.measurableSet_mem : MeasurableSet {p : FinitePointConfiguration ℝ × ℝ | p.2 ∈ p.1.points} := by
  have heq : {p : FinitePointConfiguration ℝ × ℝ | p.2 ∈ p.1.points} =
      ⋃ n : ℕ, {p | ((FinitePointConfiguration.sink^[n]) p.1).points.Nonempty ∧
        ((FinitePointConfiguration.sink^[n]) p.1).first = p.2} := by
    ext p
    simp only [mem_setOf_eq, mem_iUnion]
    constructor
    · intro h
      exact FinitePointConfiguration.exists_sink_iterate_first p.1 p.2 h
    · rintro ⟨n, hn, heq⟩
      have hmem : ((FinitePointConfiguration.sink^[n]) p.1).first ∈
          ((FinitePointConfiguration.sink^[n]) p.1).points := by
        simp [FinitePointConfiguration.first, hn, Finset.min'_mem]
      rw [heq] at hmem
      exact (FinitePointConfiguration.sink_iterate_subset p.1 n) hmem
  rw [heq]
  apply MeasurableSet.iUnion
  intro n
  have hm : Measurable (fun p : FinitePointConfiguration ℝ × ℝ =>
      (FinitePointConfiguration.sink^[n]) p.1) :=
    (FinitePointConfiguration.measurable_sink.iterate n).comp measurable_fst
  have ha : MeasurableSet {p : FinitePointConfiguration ℝ × ℝ |
      ((FinitePointConfiguration.sink^[n]) p.1).points.Nonempty} :=
    hm FinitePointConfiguration.measurableSet_nonempty
  have hb : MeasurableSet {p : FinitePointConfiguration ℝ × ℝ |
      ((FinitePointConfiguration.sink^[n]) p.1).first = p.2} :=
    measurableSet_eq_fun (FinitePointConfiguration.measurable_first.comp hm) measurable_snd
  exact ha.inter hb

end ParetoPeeling
