import ParetoPeeling.Proofs.Thm81.LowerViscosityOneConeRat
import ParetoPeeling.Proofs.Thm81.ConeGapFinite
import ParetoPeeling.Steps.Thm81.BoundaryRealLimits
import ParetoPeeling.Steps.Thm81.PoissonOpenOccupancy
import ParetoPeeling.Steps.Thm81.MovingIntervalLaw
import ParetoPeeling.Steps.Thm81.MovingIntervalBounds

/-! # The one-active-cone lower bound (A1): the almost-sure facts

The random inputs of the one-active-cone argument hold on one event of probability one: the real
half-relaxed limits, the finiteness of the samples, the occupancy of open sets, the absence of facet
ties, and the moving-interval counts along the countable family of rational data. -/

open MeasureTheory ProbabilityTheory Filter Set
open scoped InnerProductSpace

namespace ParetoPeeling.HigherDim

universe v

/-- The almost-sure facts of the one-active-cone argument. -/
theorem oneCone_ae_facts {d : ℕ} (hd : 2 ≤ d) {g : (Fin d × Bool) → Space d → ℝ}
    (hg : HasNormalizedConeShapes g) {U : Set (Space d)} (hU : IsOpen U)
    (hbd : Bornology.IsBounded U) (hEff : IsParetoEfficient linfNorm U)
    {Ω : Type v} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (X : ℕ → Ω → Set (Space d))
    (hX : ∀ n : ℕ, 1 ≤ n → IsPoissonPointProcess P (X n) (poissonIntensity U n))
    (hMB : Thm81MovingIntervalBounds.{v}) :
    ∀ᵐ ω ∂P,
      (∀ x, (((lowerHalfRelaxedLimit (fun n => rescaledHeight linfNorm n (X n ω)) x).toReal : ℝ)
          : EReal) = lowerHalfRelaxedLimit (fun n => rescaledHeight linfNorm n (X n ω)) x) ∧
      (∀ n : ℕ, 1 ≤ n → (X n ω).Finite ∧ X n ω ⊆ U) ∧
      (∀ B : Set (Space d), IsOpen B → B.Nonempty → B ⊆ U →
        ∀ᶠ n in atTop, (X n ω ∩ B).Nonempty) ∧
      (∀ (ks : Fin d × Bool) (n : ℕ), 1 ≤ n → ∀ x ∈ X n ω ∩ U, ∀ y ∈ X n ω ∩ U, x ≠ y →
        ConeLE (linfCone ks.1 ks.2) x y → y - x ∈ interior (linfCone ks.1 ks.2)) ∧
      (∀ (ks : Fin d × Bool) (rQ ra : Fin d → ℚ) (M : ℕ),
        ratPoint rQ ∈ interior (linfCone ks.1 ks.2) →
        (∀ z ∈ coneInterval (linfCone ks.1 ks.2) (ratPoint rQ), ratPoint ra + z ∈ U) →
        ∀ᶠ n : ℕ in atTop, |(n : ℝ) ^ (-(1 / (d : ℝ))) *
          ((coneLongestChain (linfCone ks.1 ks.2)
            (X n ω ∩ {w | w - ratPoint ra ∈ coneInterval (linfCone ks.1 ks.2) (ratPoint rQ)})).toNat
            : ℝ) - g ks (ratPoint rQ)| ≤ 1 / ((M : ℝ) + 1)) := by
  obtain ⟨C, hC, hreal⟩ := poisson_exists_ae_real_peeling_limits_with_boundary hd hU hbd hEff X hX
  have hfin := coneGap_ae_finite_inside hU hbd X hX
  have hocc := poisson_ae_eventually_occupies_all_open X hbd
    (Filter.eventually_atTop.2 ⟨1, fun n hn => hX n hn⟩)
  have hties : ∀ n : ℕ, ∀ᵐ ω ∂P, ∀ ks : Fin d × Bool, 1 ≤ n → ∀ x ∈ X n ω ∩ U,
      ∀ y ∈ X n ω ∩ U, x ≠ y → ConeLE (linfCone ks.1 ks.2) x y →
        y - x ∈ interior (linfCone ks.1 ks.2) := by
    intro n
    by_cases hn : 1 ≤ n
    · have h : ∀ ks : Fin d × Bool, ∀ᵐ ω ∂P, ∀ x ∈ X n ω ∩ U, ∀ y ∈ X n ω ∩ U, x ≠ y →
          ConeLE (linfCone ks.1 ks.2) x y → y - x ∈ interior (linfCone ks.1 ks.2) :=
        fun ks => ae_no_facet_ties_of_poissonIntensity (hX n hn) hU.measurableSet hbd ks.1 ks.2
      filter_upwards [ae_all_iff.2 h] with ω hω
      intro ks _
      exact hω ks
    · exact ae_of_all _ fun ω ks h => absurd h hn
  have hties' := ae_all_iff.2 hties
  have hmi : ∀ (ks : Fin d × Bool) (rQ ra : Fin d → ℚ) (M : ℕ), ∀ᵐ ω ∂P,
      (ratPoint rQ ∈ interior (linfCone ks.1 ks.2) ∧
        ∀ z ∈ coneInterval (linfCone ks.1 ks.2) (ratPoint rQ), ratPoint ra + z ∈ U) →
      ∀ᶠ n : ℕ in atTop, |(n : ℝ) ^ (-(1 / (d : ℝ))) *
        ((coneLongestChain (linfCone ks.1 ks.2)
          (X n ω ∩ {w | w - ratPoint ra ∈ coneInterval (linfCone ks.1 ks.2) (ratPoint rQ)})).toNat
          : ℝ) - g ks (ratPoint rQ)| ≤ 1 / ((M : ℝ) + 1) := by
    intro ks rQ ra M
    by_cases hc : ratPoint rQ ∈ interior (linfCone ks.1 ks.2) ∧
        ∀ z ∈ coneInterval (linfCone ks.1 ks.2) (ratPoint rQ), ratPoint ra + z ∈ U
    · obtain ⟨ρ, hρ, -, hae⟩ := hMB d hd g hg U hU hbd Ω P X hX ks (ratPoint rQ) hc.1
        (ratPoint ra) hc.2 (1 / ((M : ℝ) + 1)) (by positivity)
      filter_upwards [hae] with ω hω
      intro _
      filter_upwards [hω] with n hn
      exact hn (ratPoint ra) (by rw [dist_self]; exact hρ)
    · exact ae_of_all _ fun ω h => absurd h hc
  have hE5 := ae_all_iff.2 fun ks : Fin d × Bool => ae_all_iff.2 fun rQ : Fin d → ℚ =>
    ae_all_iff.2 fun ra : Fin d → ℚ => ae_all_iff.2 fun M : ℕ => hmi ks rQ ra M
  filter_upwards [hreal, hfin, hocc, hties', hE5] with ω h1 h2 h3 h4 h5
  exact ⟨h1.1, fun n hn => h2 n hn, h3, fun ks n hn x hx y hy hxy hc => h4 n ks hn x hx y hy hxy hc,
    fun ks rQ ra M hq hcont => h5 ks rQ ra M ⟨hq, hcont⟩⟩

end ParetoPeeling.HigherDim
