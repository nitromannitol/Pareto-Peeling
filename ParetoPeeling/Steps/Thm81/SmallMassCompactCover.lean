import ParetoPeeling.Steps.Thm81.PoissonConcentrationLimit
import Mathlib.MeasureTheory.Measure.Regular

/-! Finite small-mass open covers of compact sets. -/

open Set MeasureTheory
open scoped ENNReal

namespace ParetoPeeling.HigherDim

/-- A compact set admits a finite open cover whose members have arbitrarily
small mass under a locally finite measure with null singletons. -/
theorem exists_finite_open_cover_small_mass {α : Type*} [TopologicalSpace α]
    [T2Space α] [MeasurableSpace α] [BorelSpace α] {μ : Measure α}
    [IsLocallyFiniteMeasure μ] [Measure.InnerRegularCompactLTTop μ]
    [NullSingletonClass μ] (K : Set α) (hK : IsCompact K)
    (ε : ℝ≥0∞) (hε : 0 < ε) :
    ∃ (n : ℕ) (V : Fin n → Set α),
      (∀ i, IsOpen (V i)) ∧ K ⊆ ⋃ i, V i ∧ ∀ i, μ (V i) < ε := by
  classical
  have hex (x : α) : ∃ V : Set α, x ∈ V ∧ IsOpen V ∧ μ V < ε := by
    obtain ⟨V, hsub, hVo, hmass⟩ := (isCompact_singleton : IsCompact ({x} : Set α)).exists_isOpen_lt_of_lt (μ := μ)
      ε (by simpa using hε)
    exact ⟨V, hsub (by simp), hVo, hmass⟩
  choose V hVmem hVo hVmass using hex
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover V hVo (by
    intro x hx
    exact mem_iUnion.mpr ⟨x, hVmem x⟩)
  let e : Fin t.card ≃ ↥(↑t : Set α) := t.equivFin.symm
  refine ⟨t.card, fun i => V (e i), fun i => hVo _, ?_, fun i => hVmass _⟩
  intro x hx
  have hx' : x ∈ ⋃ y ∈ t, V y := ht hx
  obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.mp hx'
  exact mem_iUnion.mpr ⟨e.symm ⟨y, hy⟩, by simpa using hxy⟩

end ParetoPeeling.HigherDim
