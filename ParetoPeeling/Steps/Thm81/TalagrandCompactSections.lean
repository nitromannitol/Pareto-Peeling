import ParetoPeeling.Steps.Thm81.TalagrandCompactMeasurable
import Mathlib.Data.Fin.Tuple.Basic

/-! # Compact sections and projections

Compact product events have compact coordinate sections and projections
when the coordinate spaces are compact Hausdorff.
-/

open Set

namespace ParetoPeeling.HigherDim

/-- The tail projection of a compact set is compact. -/
theorem isCompact_fin_tail_image
    {n : ℕ} {α : Fin (n + 1) → Type} [∀ i, TopologicalSpace (α i)]
    (A : Set (∀ i, α i)) (hA : IsCompact A) :
    IsCompact (Fin.tail '' A) := by
  apply hA.image
  exact continuous_pi fun i => continuous_apply i.succ

/-- A coordinate section of a compact product set is compact. -/
theorem isCompact_fin_cons_section
    {n : ℕ} {α : Fin (n + 1) → Type} [∀ i, TopologicalSpace (α i)]
    [∀ i, CompactSpace (α i)] [∀ i, T2Space (α i)]
    (A : Set (∀ i, α i)) (hA : IsCompact A) (y : α 0) :
    IsCompact {x : ∀ i : Fin n, α i.succ | Fin.cons y x ∈ A} := by
  have hc : Continuous (fun x : ∀ i : Fin n, α i.succ => Fin.cons y x) :=
    continuous_const.finCons continuous_id
  exact (hA.isClosed.preimage hc).isCompact

/-- The pair representation of a compact product set is compact. -/
theorem isCompact_fin_cons_pair_preimage
    {n : ℕ} {α : Fin (n + 1) → Type} [∀ i, TopologicalSpace (α i)]
    [∀ i, CompactSpace (α i)] [∀ i, T2Space (α i)]
    (A : Set (∀ i, α i)) (hA : IsCompact A) :
    IsCompact ((fun p : (∀ i : Fin n, α i.succ) × α 0 => Fin.cons p.2 p.1) ⁻¹' A) := by
  have hc : Continuous (fun p : (∀ i : Fin n, α i.succ) × α 0 => Fin.cons p.2 p.1) :=
    continuous_snd.finCons continuous_fst
  exact (hA.isClosed.preimage hc).isCompact

end ParetoPeeling.HigherDim
