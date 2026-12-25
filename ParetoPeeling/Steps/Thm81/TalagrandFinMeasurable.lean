import ParetoPeeling.Steps.Thm81.TalagrandCompactSections

/-! # Measurable finite-product coordinate insertion

Coordinate insertion is measurable under the Borel assumptions used for
compact product events.
-/

open MeasureTheory

namespace ParetoPeeling.HigherDim

/-- Inserting a fixed first coordinate is measurable. -/
theorem measurable_fin_cons_fixed
    {n : ℕ} {α : Fin (n + 1) → Type} [∀ i, TopologicalSpace (α i)]
    [MeasurableSpace (∀ i, α i)] [BorelSpace (∀ i, α i)]
    [MeasurableSpace (∀ i : Fin n, α i.succ)]
    [OpensMeasurableSpace (∀ i : Fin n, α i.succ)] (y : α 0) :
    Measurable (fun x : ∀ i : Fin n, α i.succ => Fin.cons y x) := by
  have hc : Continuous (fun x : ∀ i : Fin n, α i.succ => Fin.cons y x) :=
    continuous_const.finCons continuous_id
  exact hc.measurable

/-- The pair representation of coordinate insertion is measurable. -/
theorem measurable_fin_cons_pair
    {n : ℕ} {α : Fin (n + 1) → Type} [∀ i, TopologicalSpace (α i)]
    [MeasurableSpace (∀ i, α i)] [BorelSpace (∀ i, α i)]
    [MeasurableSpace ((∀ i : Fin n, α i.succ) × α 0)]
    [OpensMeasurableSpace ((∀ i : Fin n, α i.succ) × α 0)] :
    Measurable (fun p : (∀ i : Fin n, α i.succ) × α 0 => Fin.cons p.2 p.1) := by
  have hc : Continuous (fun p : (∀ i : Fin n, α i.succ) × α 0 => Fin.cons p.2 p.1) :=
    continuous_snd.finCons continuous_fst
  exact hc.measurable

end ParetoPeeling.HigherDim
