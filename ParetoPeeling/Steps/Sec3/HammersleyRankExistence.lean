import ParetoPeeling.Steps.Sec3.HammersleyDiscrepancyConsistency

/-! # Existence of ranked coupled discrepancies

The unbounded discrepancy count gives a particle of every positive finite
rank in the coupled cloud at a fixed positive time.
-/

open Set MeasureTheory ProbabilityTheory Filter Topology
namespace ParetoPeeling

/-- Every positive rank occurs in a finite cutoff of the coupled cloud at a
fixed positive time. -/
theorem IsPoissonPointProcess.ae_exists_coupledDiscrepancy_rank
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : Ω → Set Plane}
    (hZ : IsPoissonPointProcess P Z volume) (T γ δ : ℝ)
    (hT : 0 < T) (hγ : 0 < γ) (hγδ : γ < δ) :
    ∀ᵐ ω ∂P, ∀ (hsrcA : HammersleyLeftFinite (hammersleyPoissonSources (Z ω) γ))
      (hsrcB : HammersleyLeftFinite (hammersleyPoissonSources (Z ω) δ))
      (hE : HammersleyUpdatesLeftFinite (hammersleyCoupledPoissonEvents (Z ω) T γ δ))
      (hties : ∀ p ∈ hammersleyCoupledPoissonEvents (Z ω) T γ δ,
        ∀ q ∈ hammersleyCoupledPoissonEvents (Z ω) T γ δ, p.1 = q.1 → p = q)
      (k : ℕ), 0 < k → ∃ R d : ℝ, 0 ≤ R ∧ d ≤ R ∧
        d ∈ hammersleyCoupledCloudUpper (hammersleyPoissonSources (Z ω) δ) hsrcB
              (hammersleyCoupledPoissonEvents (Z ω) T γ δ) hE hties R \
            hammersleyCoupledCloudLower (hammersleyPoissonSources (Z ω) γ) hsrcA
              (hammersleyCoupledPoissonEvents (Z ω) T γ δ) hE hties R ∧
        ((hammersleyCoupledCloudUpper (hammersleyPoissonSources (Z ω) δ) hsrcB
              (hammersleyCoupledPoissonEvents (Z ω) T γ δ) hE hties R \
            hammersleyCoupledCloudLower (hammersleyPoissonSources (Z ω) γ) hsrcA
              (hammersleyCoupledPoissonEvents (Z ω) T γ δ) hE hties R).filter
                (fun y => y ≤ d)).card = k := by
  classical
  filter_upwards [hZ.ae_coupledDiscrepancies_unbounded T γ δ hT hγ hγδ] with ω hω
  intro hsrcA hsrcB hE hties k hk
  obtain ⟨n, hn⟩ := hω hsrcA hsrcB hE hties k
  let R : ℝ := (n : ℝ) + 2
  let D := hammersleyCoupledCloudUpper (hammersleyPoissonSources (Z ω) δ) hsrcB
      (hammersleyCoupledPoissonEvents (Z ω) T γ δ) hE hties R \
    hammersleyCoupledCloudLower (hammersleyPoissonSources (Z ω) γ) hsrcA
      (hammersleyCoupledPoissonEvents (Z ω) T γ δ) hE hties R
  have hkD : k ≤ D.card := hn.trans (Finset.card_le_card (Finset.filter_subset _ _))
  obtain ⟨d, hd, hrank⟩ := exists_point_of_finset_rank D k hk hkD
  have hdR : d ≤ R := hammersleyCoupledCloudUpper_le _ _ _ _ _ R d (Finset.mem_sdiff.mp hd).1
  exact ⟨R, d, by positivity, hdR, hd, hrank⟩

/-- A point realizes a specified positive rank in a finite cutoff of the
coupled cloud. -/
def HammersleyCoupledRankWitness (Z : Set Plane) (T γ δ : ℝ) (k : ℕ) (d : ℝ) : Prop :=
  ∃ (hsrcA : HammersleyLeftFinite (hammersleyPoissonSources Z γ))
    (hsrcB : HammersleyLeftFinite (hammersleyPoissonSources Z δ))
    (hE : HammersleyUpdatesLeftFinite (hammersleyCoupledPoissonEvents Z T γ δ))
    (hties : ∀ p ∈ hammersleyCoupledPoissonEvents Z T γ δ,
      ∀ q ∈ hammersleyCoupledPoissonEvents Z T γ δ, p.1 = q.1 → p = q)
    (R : ℝ), 0 ≤ R ∧ d ≤ R ∧
      d ∈ hammersleyCoupledCloudUpper (hammersleyPoissonSources Z δ) hsrcB
            (hammersleyCoupledPoissonEvents Z T γ δ) hE hties R \ 
          hammersleyCoupledCloudLower (hammersleyPoissonSources Z γ) hsrcA
            (hammersleyCoupledPoissonEvents Z T γ δ) hE hties R ∧
      ((hammersleyCoupledCloudUpper (hammersleyPoissonSources Z δ) hsrcB
            (hammersleyCoupledPoissonEvents Z T γ δ) hE hties R \ 
          hammersleyCoupledCloudLower (hammersleyPoissonSources Z γ) hsrcA
            (hammersleyCoupledPoissonEvents Z T γ δ) hE hties R).filter (fun y => y ≤ d)).card = k

/-- For every positive rank, the coupled Poisson cloud almost surely has a
point realizing that rank at a fixed positive time. -/
theorem IsPoissonPointProcess.ae_exists_coupledRankWitness
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : Ω → Set Plane}
    (hZ : IsPoissonPointProcess P Z volume) (T γ δ : ℝ)
    (hT : 0 < T) (hγ : 0 < γ) (hγδ : γ < δ) :
    ∀ᵐ ω ∂P, ∀ k : ℕ, 0 < k → ∃ d, HammersleyCoupledRankWitness (Z ω) T γ δ k d := by
  have hδ : 0 < δ := hγ.trans hγδ
  filter_upwards [hZ.ae_exists_coupledDiscrepancy_rank T γ δ hT hγ hγδ,
    poisson_hammersleyCoupling_exists P Z hZ T γ δ hγδ.le hδ] with ω hr hc
  obtain ⟨hA, hB, hE, hties, _⟩ := hc
  intro k hk
  obtain ⟨R, d, hR, hdR, hd, hrank⟩ := hr hA hB hE hties k hk
  exact ⟨d, hA, hB, hE, hties, R, hR, hdR, hd, hrank⟩

end ParetoPeeling
