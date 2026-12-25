import ParetoPeeling.Steps.Thm81.TalagrandCompactDistance
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-! # Measurability of compact convex distance

Lower semicontinuity gives a measurable convex distance whenever open
sets of the product space are measurable.
-/

open MeasureTheory

namespace ParetoPeeling.HigherDim

/-- Convex distance to a compact nonempty set is measurable. -/
theorem measurable_talagrandConvexDistance_of_compact
    {ι : Type} [Fintype ι] [DecidableEq ι]
    {α : ι → Type} [∀ i, TopologicalSpace (α i)] [∀ i, T2Space (α i)]
    [∀ i, DecidableEq (α i)]
    [MeasurableSpace (∀ i, α i)] [OpensMeasurableSpace (∀ i, α i)]
    (A : Set (∀ i, α i)) (hA : IsCompact A) (hne : A.Nonempty) :
    Measurable (talagrandConvexDistance A) :=
  (lowerSemicontinuous_talagrandConvexDistance A hA hne).measurable

end ParetoPeeling.HigherDim
