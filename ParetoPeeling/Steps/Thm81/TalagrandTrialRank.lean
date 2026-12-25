import ParetoPeeling.Steps.Thm81.TalagrandFiniteCertificate

/-! Product concentration for trial ranks with deletion certificates. -/

open MeasureTheory Set

namespace ParetoPeeling.HigherDim

/-- If a rank has an `a`-trial witness whose unchanged trials always give a
lower bound on the new rank, its two level events satisfy the Talagrand
product bound. Longest-chain witnesses have this retention property. -/
theorem talagrand_trial_rank_level_bound
    (hTal : TalagrandProductConcentrationInput)
    (ι : Type) [Fintype ι] [DecidableEq ι]
    (α : ι → Type) [∀ i, MeasurableSpace (α i)] [∀ i, DecidableEq (α i)]
    (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]
    (Z : (∀ i, α i) → ℕ) (a b : ℕ) (ha : 0 < a) (hab : b ≤ a)
    (hA : MeasurableSet {x | Z x ≤ b})
    (hretain : ∀ x, a ≤ Z x → ∃ S : Finset ι, S.card = a ∧
      ∀ y, (S.filter fun i => x i = y i).card ≤ Z y) :
    (Measure.pi μ {x | Z x ≤ b}).toReal *
        (Measure.pi μ {x | a ≤ Z x}).toReal ≤
      Real.exp (-(((a : ℝ) - b)^2) / (4 * a)) := by
  classical
  apply talagrand_product_bound_of_finite_certificates hTal ι α μ _ _ hA a b ha hab
  intro x hx
  obtain ⟨S, hS, hretainS⟩ := hretain x hx
  refine ⟨S, hS, ?_⟩
  intro y hy
  have hparts := Finset.card_filter_add_card_filter_not (s := S) (fun i => x i = y i)
  have hsame := (hretainS y).trans hy
  rw [hS] at hparts
  simp only [ne_eq]
  omega

end ParetoPeeling.HigherDim
