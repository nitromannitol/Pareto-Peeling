import ParetoPeeling.Steps.Thm81.PoissonSplitCounts

/-! Grouping independent events into disjoint pairs. -/

open Set MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

namespace ParetoPeeling.HigherDim

/-- Intersections of independent events indexed by disjoint pairs remain independent. -/
theorem iIndepSet_pair_inter {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {P : Measure Ω} [IsProbabilityMeasure P] (A : ι × Bool → Set Ω)
    (hA : ∀ p, MeasurableSet (A p)) (h : iIndepSet A P) :
    iIndepSet (fun i => A (i, false) ∩ A (i, true)) P := by
  classical
  apply (iIndepSet_iff_meas_biInter (fun i => (hA _).inter (hA _))).2
  intro s
  have hs := h.meas_biInter (s.product Finset.univ)
  have hs' : (⋂ p ∈ s.product Finset.univ, A p) =
      ⋂ i ∈ s, (A (i, false) ∩ A (i, true)) := by
    ext x
    simp [Prod.forall, Bool.forall_bool, ← imp_and]
  rw [hs'] at hs
  have hpair (i : ι) : P (A (i, false) ∩ A (i, true)) =
      P (A (i, false)) * P (A (i, true)) := by
    have hp := h.meas_biInter (({i} : Finset ι).product Finset.univ)
    simpa [Finset.prod_product, inter_comm, mul_comm] using hp
  simp only [hpair]
  simpa [Finset.prod_product, inter_comm, mul_comm] using hs

end ParetoPeeling.HigherDim
