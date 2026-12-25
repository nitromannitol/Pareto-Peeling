import ParetoPeeling.Steps.Sec3.HammersleyEventKernel

/-! # Measurable sums over finite configurations

Enumerating a finite configuration by successive sink removals makes sums of
measurable point observables measurable.
-/

open MeasureTheory ProbabilityTheory Set
namespace ParetoPeeling

open Classical in
/-- A finite sum can be evaluated along successive leftmost removals. -/
theorem FinitePointConfiguration.sum_eq_sink_iterates (A : FinitePointConfiguration ℝ) (g : ℝ → ℝ) (n : ℕ) (hn : A.points.card ≤ n) :
    (∑ x ∈ A.points, g x) =
      ∑ i ∈ Finset.range n,
        if ((FinitePointConfiguration.sink^[i]) A).points.Nonempty then
          g (((FinitePointConfiguration.sink^[i]) A).first) else 0 := by
  classical
  induction n generalizing A with
  | zero =>
    have hempty : A.points = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hn)
    simp [hempty]
  | succ n ih =>
    by_cases hA : A.points.Nonempty
    · have hcard : A.sink.points.card ≤ n := by
        have hm := Finset.min'_mem A.points hA
        have hc : 0 < A.points.card := Finset.card_pos.mpr hA
        change (hammersleySink A.points).card ≤ n
        simp only [hammersleySink, dif_pos hA, Finset.card_erase_of_mem hm]
        omega
      have hsum := Finset.sum_erase_add A.points g (Finset.min'_mem A.points hA)
      rw [Finset.sum_range_succ']
      simp only [Function.iterate_zero_apply, if_pos hA]
      simp only [Function.iterate_succ_apply]
      rw [← ih A.sink hcard]
      simpa [FinitePointConfiguration.sink, hammersleySink, hA,
        FinitePointConfiguration.first, add_comm] using hsum.symm
    · have hempty : A.points = ∅ := Finset.not_nonempty_iff_eq_empty.mp hA
      have hsink : A.sink = A := by
        cases A with
        | mk A =>
          simp only at hempty
          subst A
          rfl
      rw [Finset.sum_range_succ']
      simp only [Function.iterate_zero_apply, if_neg hA, add_zero,
        Function.iterate_succ_apply, hsink]
      rw [← ih A (by simp [hempty])]


open Classical in
/-- Sums of measurable observables over a finite configuration are measurable. -/
theorem FinitePointConfiguration.measurable_sum (Φ : ℝ × FinitePointConfiguration ℝ → ℝ) (hΦ : Measurable Φ) :
    Measurable (fun A : FinitePointConfiguration ℝ => ∑ x ∈ A.points, Φ (x, A)) := by
  classical
  have hN (n : ℕ) : Measurable (fun A : FinitePointConfiguration ℝ =>
      ∑ i ∈ Finset.range n,
        if ((FinitePointConfiguration.sink^[i]) A).points.Nonempty then
          Φ (((FinitePointConfiguration.sink^[i]) A).first, A) else 0) := by
    apply Finset.measurable_sum
    intro i _
    have hm : Measurable (FinitePointConfiguration.sink^[i]) :=
      FinitePointConfiguration.measurable_sink.iterate i
    have hactive : MeasurableSet {A : FinitePointConfiguration ℝ |
        ((FinitePointConfiguration.sink^[i]) A).points.Nonempty} :=
      hm FinitePointConfiguration.measurableSet_nonempty
    exact Measurable.ite hactive
      (hΦ.comp ((FinitePointConfiguration.measurable_first.comp hm).prodMk measurable_id)) measurable_const
  have hc : Measurable (fun A : FinitePointConfiguration ℝ => A.points.card) := by
    simpa [FinitePointConfiguration.count] using
      (FinitePointConfiguration.measurable_count (α := ℝ) MeasurableSet.univ)
  have hAll : Measurable (fun p : FinitePointConfiguration ℝ × ℕ =>
      ∑ i ∈ Finset.range p.2,
        if ((FinitePointConfiguration.sink^[i]) p.1).points.Nonempty then
          Φ (((FinitePointConfiguration.sink^[i]) p.1).first, p.1) else 0) := by
    apply measurable_from_prod_countable_left
    intro n
    exact hN n
  have h := hAll.comp (measurable_id.prodMk hc)
  convert h using 1
  ext A
  exact FinitePointConfiguration.sum_eq_sink_iterates A (fun x => Φ (x, A)) A.points.card le_rfl

end ParetoPeeling
