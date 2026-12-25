import ParetoPeeling.Steps.Thm81.TalagrandCodingTransfer
import ParetoPeeling.Steps.Thm81.TalagrandMeasurableCoding

/-! # Convex-distance concentration on finite products

Countable Boolean coding and the compact-product theorem give Talagrand's
convex-distance inequality on products indexed by `Fin n`.
-/

open MeasureTheory Set TopologicalSpace

namespace ParetoPeeling.HigherDim

/-- Talagrand's convex-distance inequality for arbitrary measurable spaces
indexed by `Fin n`. -/
theorem talagrand_tail_fin
    {n : ℕ} (α : Fin n → Type) [∀ i, MeasurableSpace (α i)]
    [∀ i, DecidableEq (α i)]
    (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]
    (A : Set (∀ i, α i)) (hA : MeasurableSet A) (hne : A.Nonempty)
    (r : ℝ) (hr : 0 ≤ r) :
    (Measure.pi μ A).toReal *
      (Measure.pi μ {x | r ≤ talagrandConvexDistance A x}).toReal ≤
        Real.exp (-(r ^ 2) / 4) := by
  classical
  obtain ⟨κ, hκ, f, B, hf, hB, hBA⟩ := exists_countable_boolean_coordinate_coding A hA
  letI : Countable κ := hκ
  exact talagrand_tail_fin_of_coordinate_coding μ f hf A hne B hB hBA r hr

end ParetoPeeling.HigherDim
