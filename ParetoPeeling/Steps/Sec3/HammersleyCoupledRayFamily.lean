import ParetoPeeling.Steps.Sec3.HammersleyCoupledRayCounts

/-! # Stationary counts on rational space-time rays

A single planar Poisson cloud gives a countable family of measurable
coupled particle counts with their stationary marginal laws.
-/

open Set MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal ProbabilityTheory
namespace ParetoPeeling

/-- The nonnegative spatial location of a rational ray at integer time. -/
noncomputable def hammersleyRayPosition (q : ℚ) (n : ℕ) : ℝ :=
  max (q : ℝ) 0 * ((n : ℝ) + 1)

/-- Every rational ray position is nonnegative. -/
theorem hammersleyRayPosition_nonneg (q : ℚ) (n : ℕ) : 0 ≤ hammersleyRayPosition q n :=
  mul_nonneg (le_max_right _ _) (by positivity)

/-- For all rational rays and integer times, the common cloud admits
measurable ordered counts with the stationary Poisson laws. -/
theorem IsPoissonPointProcess.exists_coupledRayCountFamily
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : Ω → Set Plane}
    (hZ : IsPoissonPointProcess P Z volume) (γ δ : ℝ) (hγ : 0 < γ) (hγδ : γ ≤ δ) :
    ∃ Nγ Nδ : ℚ → ℕ → Ω → ℕ,
      (∀ q n, Measurable (Nγ q n)) ∧ (∀ q n, Measurable (Nδ q n)) ∧
      (∀ (q : ℚ) (hq : 0 ≤ (q : ℝ)) n, P.map (Nγ q n) =
        poissonMeasure ⟨(γ * q) * ((n : ℝ) + 1), mul_nonneg (mul_nonneg hγ.le hq) (by positivity)⟩) ∧
      (∀ (q : ℚ) (hq : 0 ≤ (q : ℝ)) n, P.map (Nδ q n) =
        poissonMeasure ⟨(δ * q) * ((n : ℝ) + 1),
          mul_nonneg (mul_nonneg (hγ.trans_le hγδ).le hq) (by positivity)⟩) ∧
      (∀ q n ω, Nγ q n ω ≤ Nδ q n ω) ∧
      ∀ (q : ℚ) (n : ℕ), ∀ᵐ ω ∂P,
        ∀ (hsrcA : HammersleyLeftFinite (hammersleyPoissonSources (Z ω) γ))
          (hsrcB : HammersleyLeftFinite (hammersleyPoissonSources (Z ω) δ))
          (hE : HammersleyUpdatesLeftFinite (hammersleyCoupledPoissonEvents (Z ω) ((n : ℝ) + 1) γ δ))
          (hties : ∀ p ∈ hammersleyCoupledPoissonEvents (Z ω) ((n : ℝ) + 1) γ δ,
            ∀ r ∈ hammersleyCoupledPoissonEvents (Z ω) ((n : ℝ) + 1) γ δ, p.1 = r.1 → p = r),
          Nγ q n ω = ((hammersleyCoupledCloudLower (hammersleyPoissonSources (Z ω) γ) hsrcA
              (hammersleyCoupledPoissonEvents (Z ω) ((n : ℝ) + 1) γ δ) hE hties
              (hammersleyRayPosition q n + 1)).filter (fun y => y ≤ hammersleyRayPosition q n)).card ∧
          Nδ q n ω = ((hammersleyCoupledCloudUpper (hammersleyPoissonSources (Z ω) δ) hsrcB
              (hammersleyCoupledPoissonEvents (Z ω) ((n : ℝ) + 1) γ δ) hE hties
              (hammersleyRayPosition q n + 1)).filter (fun y => y ≤ hammersleyRayPosition q n)).card := by
  classical
  have hex (q : ℚ) (n : ℕ) := hZ.exists_coupledRayCounts ((n : ℝ) + 1)
    (hammersleyRayPosition q n) γ δ (by positivity) (hammersleyRayPosition_nonneg q n) hγ hγδ
  choose Nγ Nδ hmγ hmδ hlγ hlδ hord hactual using hex
  refine ⟨Nγ, Nδ, hmγ, hmδ, ?_, ?_, hord, hactual⟩
  · intro q hq n
    have h := hlγ q n
    simp only [hammersleyRayPosition, max_eq_left hq] at h
    convert h using 1
    congr 1
    apply NNReal.eq
    ring
  · intro q hq n
    have h := hlδ q n
    simp only [hammersleyRayPosition, max_eq_left hq] at h
    convert h using 1
    congr 1
    apply NNReal.eq
    ring

end ParetoPeeling
