import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Analysis.SpecialFunctions.Exp

open MeasureTheory Set
open scoped BigOperators

/-- Talagrand's convex distance: the supremum over nonnegative unit Euclidean
weights of the infimum of the weighted Hamming distance to `A`. This is the
support-function formulation of the distance from the origin to the convex
hull of the coordinate-disagreement vectors in the source's definition. -/
noncomputable def talagrandConvexDistance {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, DecidableEq (α i)]
    (A : Set (∀ i, α i)) (x : ∀ i, α i) : ℝ :=
  sSup {z | ∃ w : ι → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, (w i) ^ 2) ≤ 1 ∧
    z = sInf ((fun y : ∀ i, α i => ∑ i, if x i ≠ y i then w i else 0) '' A)}

/-- Literature input: M. Talagrand, *Concentration of measure and isoperimetric
inequalities in product spaces*, Publ. Math. IHES 81 (1995), Theorem 4.1.1,
inequality (4.1.3), pp. 123–124. The convex distance is represented by the
supremum of weighted Hamming distances as described above. -/
def TalagrandProductConcentrationInput : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι]
    (α : ι → Type) [∀ i, MeasurableSpace (α i)] [∀ i, DecidableEq (α i)]
    (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]
    (A : Set (∀ i, α i)), MeasurableSet A → A.Nonempty →
    ∀ r : ℝ, 0 ≤ r →
      (Measure.pi μ A).toReal *
        (Measure.pi μ {x | r ≤ talagrandConvexDistance A x}).toReal ≤
          Real.exp (-(r ^ 2) / 4)
