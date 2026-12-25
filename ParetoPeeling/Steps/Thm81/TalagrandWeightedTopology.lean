import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.Topology.Separation.Hausdorff

/-! # Lower semicontinuity of weighted disagreement

On finite products of Hausdorff spaces, weighted disagreement is lower
semicontinuous. This supports measurable convex distances to compact sets.
-/

open Set
open scoped BigOperators

namespace ParetoPeeling.HigherDim

/-- Weighted Hamming disagreement is lower semicontinuous on pairs of
configurations when the coordinate weights are nonnegative. -/
theorem lowerSemicontinuous_weighted_disagreement
    {ι : Type} [Fintype ι] [DecidableEq ι]
    {α : ι → Type} [∀ i, TopologicalSpace (α i)] [∀ i, T2Space (α i)]
    [∀ i, DecidableEq (α i)] (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) :
    LowerSemicontinuous (fun p : (∀ i, α i) × (∀ i, α i) =>
      ∑ i, if p.1 i ≠ p.2 i then w i else 0) := by
  classical
  refine lowerSemicontinuous_sum (a := Finset.univ)
    (f := fun i (p : (∀ i, α i) × (∀ i, α i)) =>
      if p.1 i ≠ p.2 i then w i else 0) ?_
  intro i hi
  have hleft : Continuous (fun p : (∀ i, α i) × (∀ i, α i) => p.1 i) :=
    (continuous_apply i).comp continuous_fst
  have hright : Continuous (fun p : (∀ i, α i) × (∀ i, α i) => p.2 i) :=
    (continuous_apply i).comp continuous_snd
  have hopen : IsOpen {p : (∀ i, α i) × (∀ i, α i) | p.1 i ≠ p.2 i} :=
    isOpen_ne_fun hleft hright
  have hind := hopen.lowerSemicontinuous_indicator (y := w i) (hw i)
  have heq : (fun p : (∀ i, α i) × (∀ i, α i) =>
      if p.1 i ≠ p.2 i then w i else 0) =
      Set.indicator {p : (∀ i, α i) × (∀ i, α i) | p.1 i ≠ p.2 i} (fun _ => w i) := by
    funext p
    by_cases h : p.1 i ≠ p.2 i <;> simp [h]
  rw [heq]
  exact hind

end ParetoPeeling.HigherDim
