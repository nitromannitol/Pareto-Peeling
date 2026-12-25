import ParetoPeeling.Steps.Thm81.ComparisonSteps
import ParetoPeeling.Steps.Thm81.LimitPairAssembly
import ParetoPeeling.Proofs.Sec8.PoissonRealizationRd

/-! # Comparison pair for Theorem 8.1, reduced to two almost-sure viscosity inputs

`Thm81LowerViscosityAE` and `Thm81ConeGapAE` are the two probabilistic inputs of the
half-relaxed limit argument (the lower viscosity lemma for the supersolution
inequality and the cone-gap lemma with the cone-gap upper test). Given them, `Thm81CompLimitPair`
holds: the realization of the Poisson clouds is built on a probability space in any universe, and
the half-relaxed limits `c ≤ a` are those of `poisson_ae_comparison_pair_of_viscosity_estimates`. -/

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal InnerProductSpace Topology

namespace ParetoPeeling.HigherDim

universe v

/-- **Input (A): the lower half-relaxed limit is a viscosity supersolution, almost surely.**
This is the lower viscosity lemma (the viscosity inequality for `c`). -/
def Thm81LowerViscosityAE : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ g : (Fin d × Bool) → Space d → ℝ, HasNormalizedConeShapes g →
    ∀ U : Set (Space d), IsOpen U → Bornology.IsBounded U → IsParetoEfficient linfNorm U →
    ∀ (Ω : Type v) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (X : ℕ → Ω → Set (Space d)),
      (∀ n : ℕ, 1 ≤ n → IsPoissonPointProcess P (X n) (poissonIntensity U n)) →
      ∀ᵐ ω ∂P, IsViscositySupersolution (chainHamiltonian g) 1 U
        (fun x => (lowerHalfRelaxedLimit (fun n => rescaledHeight linfNorm n (X n ω)) x).toReal)

/-- **Input (B): the cone-gap upper test holds for the upper half-relaxed limit, almost surely.**
This is the cone-gap lemma with the global cone gap of the upper estimate. -/
def Thm81ConeGapAE : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ g : (Fin d × Bool) → Space d → ℝ, HasNormalizedConeShapes g →
    ∀ U : Set (Space d), IsOpen U → Bornology.IsBounded U → IsParetoEfficient linfNorm U →
    ∀ (Ω : Type v) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (X : ℕ → Ω → Set (Space d)),
      (∀ n : ℕ, 1 ≤ n → IsPoissonPointProcess P (X n) (poissonIntensity U n)) →
      ∀ᵐ ω ∂P, ConeGapUpperTest g U
        (fun x => (upperHalfRelaxedLimit (fun n => rescaledHeight linfNorm n (X n ω)) x).toReal)

/-- A Poisson family of intensities `n U` on a probability space in any universe. -/
theorem poisson_realization_universe {d : ℕ} (hd : 0 < d) (U : Set (Space d))
    (hUb : Bornology.IsBounded U) :
    ∃ (Ω : Type v) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X : ℕ → Ω → Set (Space d)), ∀ n, IsPoissonPointProcess P (X n) (poissonIntensity U n) := by
  obtain ⟨Ω₀, mΩ₀, P₀, hP₀, X₀, hX₀⟩ := ParetoPeeling.higherDim_poisson_realization hd U hUb
  have hπ : MeasurePreserving (ULift.down : ULift.{v} Ω₀ → Ω₀) (P₀.map ULift.up) P₀ := by
    refine ⟨measurable_down, ?_⟩
    rw [Measure.map_map measurable_down measurable_up]
    exact Measure.map_id
  refine ⟨ULift.{v} Ω₀, inferInstance, P₀.map ULift.up,
    Measure.isProbabilityMeasure_map measurable_up.aemeasurable, fun n ω => X₀ n ω.down, fun n => ?_⟩
  exact ParetoPeeling.higherDim_poisson_comp_measurePreserving (hX₀ n) hπ

/-- The comparison pair exists, from the two almost-sure inputs. -/
theorem thm81CompLimitPair_of_viscosity (hA : Thm81LowerViscosityAE.{v})
    (hB : Thm81ConeGapAE.{v}) : Thm81CompLimitPair := by
  intro d hd g hg U hU hbd hEff
  obtain ⟨Ω, mΩ, P, hP, X, hX⟩ := poisson_realization_universe.{v} (by omega) U hbd
  have hXn : ∀ n : ℕ, 1 ≤ n → IsPoissonPointProcess P (X n) (poissonIntensity U n) :=
    fun n _ => hX n
  have hvisc := hA d hd g hg U hU hbd hEff Ω P X hXn
  have hgap := hB d hd g hg U hU hbd hEff Ω P X hXn
  have hae := poisson_ae_comparison_pair_of_viscosity_estimates hd g hU hbd hEff X hXn hvisc hgap
  obtain ⟨ω, hω⟩ := hae.exists
  exact ⟨_, _, hω⟩

end ParetoPeeling.HigherDim
