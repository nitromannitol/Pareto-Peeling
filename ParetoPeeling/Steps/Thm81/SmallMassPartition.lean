import ParetoPeeling.Steps.Thm81.ProjectionCovers
import Mathlib.MeasureTheory.Measure.Regular

/-! Finite partitions of compact sets for measures with null singletons. -/

open Set MeasureTheory Filter
open scoped ENNReal Topology

namespace ParetoPeeling.HigherDim

/-- A compact set can be covered by finitely many disjoint measurable sets of
arbitrarily small mass when each singleton has zero mass. -/
theorem compact_disjoint_small_mass_cover {α : Type*} [TopologicalSpace α]
    [MeasurableSpace α] [BorelSpace α] (μ : Measure α) [μ.OuterRegular]
    (K : Set α) (hK : IsCompact K) (hzero : ∀ x ∈ K, μ {x} = 0)
    (ε : ℝ≥0∞) (hε : 0 < ε) :
    ∃ (n : ℕ) (C : Fin n → Set α),
      (∀ i, MeasurableSet (C i)) ∧ Pairwise (Function.onFun Disjoint C) ∧
      K ⊆ ⋃ i, C i ∧ (∀ i, μ (C i) < ε) := by
  classical
  have hneigh : ∀ x : K, ∃ U : Set α, (x : α) ∈ U ∧ IsOpen U ∧ μ U < ε := by
    intro x
    obtain ⟨U, hsub, hopen, hmass⟩ :=
      Set.exists_isOpen_lt_of_lt {x.val} ε (by rw [hzero x x.property]; exact hε)
    exact ⟨U, hsub (Set.mem_singleton x.val), hopen, hmass⟩
  choose U hmem hopen hmass using hneigh
  have hcover : K ⊆ ⋃ x : K, U x := by
    intro x hx
    exact Set.mem_iUnion.mpr ⟨⟨x, hx⟩, hmem ⟨x, hx⟩⟩
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover U hopen hcover
  let e : Fin t.card ≃ {x : K // x ∈ t} := t.equivFin.symm
  let V : Fin t.card → Set α := fun i => U (e i).val
  let C : Fin t.card → Set α := disjointed V
  refine ⟨t.card, C, ?_, ?_, ?_, ?_⟩
  · intro i
    change MeasurableSet (disjointed V i)
    rw [disjointed_apply, Finset.sup_eq_iSup]
    exact (hopen _).measurableSet.diff (MeasurableSet.iUnion fun j =>
      MeasurableSet.iUnion fun hj => (hopen _).measurableSet)
  · exact disjoint_disjointed V
  · intro x hx
    obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.mp (ht hx)
    have : x ∈ ⋃ i, V i := Set.mem_iUnion.mpr ⟨e.symm ⟨y, hy⟩, by simpa [V] using hxy⟩
    simpa [C, iUnion_disjointed] using this
  · intro i
    exact lt_of_le_of_lt (measure_mono (disjointed_subset V i)) (hmass _)

/-- Pull back a small-mass partition of the projection to a partition of a
measurable set. Equal projection values belong to the same cell. -/
theorem projection_disjoint_small_mass_cover {β : Type*} [MeasurableSpace β]
    (μ : Measure β) (B : Set β) (hB : MeasurableSet B)
    (f : β → ℝ) (hf : Measurable f) (K : Set ℝ) (hK : IsCompact K)
    (hBK : ∀ x ∈ B, f x ∈ K) (hzero : ∀ a, μ (f ⁻¹' {a}) = 0)
    [((μ.restrict B).map f).OuterRegular] (ε : ℝ≥0∞) (hε : 0 < ε) :
    ∃ (n : ℕ) (C : Fin n → Set β),
      (∀ i, MeasurableSet (C i)) ∧ (∀ i, C i ⊆ B) ∧
      Pairwise (Function.onFun Disjoint C) ∧
      (∀ x ∈ B, ∀ y ∈ B, f x = f y → ∃ i, x ∈ C i ∧ y ∈ C i) ∧
      (∀ i, μ (C i) < ε) := by
  classical
  let ν : Measure ℝ := (μ.restrict B).map f
  have hzero' : ∀ a ∈ K, ν {a} = 0 := by
    intro a ha
    rw [show ν {a} = (μ.restrict B) (f ⁻¹' {a}) from Measure.map_apply hf (measurableSet_singleton a)]
    exact le_antisymm ((Measure.restrict_le_self (f ⁻¹' {a})).trans_eq (hzero a)) bot_le
  obtain ⟨n, D, hD, hdisj, hcover, hmass⟩ :=
    compact_disjoint_small_mass_cover ν K hK hzero' ε hε
  let C : Fin n → Set β := fun i => B ∩ f ⁻¹' D i
  refine ⟨n, C, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    exact hB.inter (hf (hD i))
  · intro i
    exact inter_subset_left
  · intro i j hij
    exact (hdisj hij).preimage f |>.mono inter_subset_right inter_subset_right
  · intro x hx y hy hxy
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hcover (hBK x hx))
    exact ⟨i, ⟨hx, hi⟩, ⟨hy, by change f y ∈ D i; rw [← hxy]; exact hi⟩⟩
  · intro i
    have heq : μ (C i) = ν (D i) := by
      rw [show ν (D i) = (μ.restrict B) (f ⁻¹' D i) from Measure.map_apply hf (hD i)]
      rw [Measure.restrict_apply (hf (hD i))]
      rw [inter_comm]
    rw [heq]
    exact hmass i

end ParetoPeeling.HigherDim
