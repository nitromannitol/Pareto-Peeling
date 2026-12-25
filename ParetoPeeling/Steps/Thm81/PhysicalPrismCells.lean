import ParetoPeeling.Steps.Thm81.PrismCellDisjoint
import ParetoPeeling.Steps.Thm81.PrismShellAssembly

/-! Measurability and separation of physical prism shell cells. -/

open Set MeasureTheory
open scoped ENNReal

namespace ParetoPeeling.HigherDim

/-- A prism vertex cell mapped from normalized to physical coordinates. -/
def physicalPrismCell {d : ℕ} (i j : Fin d) (δ h ε : ℝ) (n : ℕ)
    (t : Bool) (a : Fin d) (s : Bool) : Set (Space d) :=
  prismLinear i j δ '' prismShellCell i j h ε n t a s

/-- A physical prism shell cell is measurable when the prism map is invertible. -/
theorem measurableSet_physicalPrismCell {d : ℕ} (i j : Fin d) (hji : j ≠ i)
    (δ h ε : ℝ) (hδ : δ ≠ 0) (n : ℕ) (t : Bool) (a : Fin d) (s : Bool) :
    MeasurableSet (physicalPrismCell i j δ h ε n t a s) := by
  have hc := (prismEquiv i j hji δ hδ).toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv.measurableSet_image.mpr
    (measurableSet_prismShellCell i j h ε n t a s)
  simpa [physicalPrismCell, prismEquiv] using hc

/-- Normalized vertex boxes are compact. -/
theorem isCompact_prismShellCell {d : ℕ} (i j : Fin d) (h ε : ℝ)
    (n : ℕ) (t : Bool) (a : Fin d) (s : Bool) :
    IsCompact (prismShellCell i j h ε n t a s) := by
  let c := prismShellCenter i j h n t a s
  have hs : prismShellCell i j h ε n t a s =
      (PiLp.homeomorph 2 (fun _ : Fin d => ℝ)) ⁻¹'
        Set.Icc (fun k => c k - ε) (fun k => c k + ε) := by
    ext x
    simp only [prismShellCell, Set.mem_setOf_eq, Set.mem_preimage, Set.mem_Icc, Pi.le_def]
    change (∀ k, |x k - c k| ≤ ε) ↔
      ((∀ k, c k - ε ≤ x k) ∧ ∀ k, x k ≤ c k + ε)
    constructor
    · intro hx
      constructor <;> intro k <;> have hk := abs_le.mp (hx k) <;> dsimp [c] at * <;> linarith
    · rintro ⟨hl, hu⟩ k
      apply abs_le.mpr
      constructor <;> dsimp [c] at * <;> linarith [hl k, hu k]
  rw [hs]
  exact (PiLp.homeomorph 2 (fun _ : Fin d => ℝ)).isCompact_preimage.mpr isCompact_Icc

/-- Physical prism vertex cells have finite volume. -/
theorem volume_physicalPrismCell_lt_top {d : ℕ} (i j : Fin d) (δ h ε : ℝ)
    (n : ℕ) (t : Bool) (a : Fin d) (s : Bool) :
    volume (physicalPrismCell i j δ h ε n t a s) < ∞ := by
  apply IsCompact.measure_lt_top
  exact (isCompact_prismShellCell i j h ε n t a s).image
    (prismLinear i j δ).continuous_of_finiteDimensional

/-- Injectivity preserves separation of distinct valid prism vertex cells. -/
theorem physicalPrismCell_disjoint {d : ℕ} (i j : Fin d) (hji : j ≠ i)
    (δ h ε : ℝ) (hδ : δ ≠ 0) (hh : 0 < h) (hgap : 2 * ε < h)
    (n m : ℕ) (t u : Bool) (a b : Fin d) (hai : a ≠ i) (s v : Bool)
    (hne : (n, t, a, s) ≠ (m, u, b, v)) :
    Disjoint (physicalPrismCell i j δ h ε n t a s)
      (physicalPrismCell i j δ h ε m u b v) := by
  apply Set.disjoint_left.mpr
  rintro z ⟨x, hx, rfl⟩ ⟨y, hy, he⟩
  have hxy := prismLinear_injective i j hji δ hδ he
  subst y
  exact (Set.disjoint_left.mp (prismShellCell_disjoint i j hh hgap n m t u a b hai s v hne)) hx hy

/-- Each physical cell belongs to its physical prism shell. -/
theorem physicalPrismCell_subset_shell {d : ℕ} (i j : Fin d) (δ h ε : ℝ)
    (n : ℕ) (t : Bool) (a : Fin d) (s : Bool) :
    physicalPrismCell i j δ h ε n t a s ⊆ physicalPrismShell i j δ h ε n := by
  rintro z ⟨x, hx, rfl⟩
  exact ⟨t, a, s, x, hx, rfl⟩

end ParetoPeeling.HigherDim
