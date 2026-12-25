import ParetoPeeling.Steps.Sec3.HammersleyIsolatedRankComparison

/-! # Independence of the lower process from sink thinning

Changing the auxiliary thinning rate leaves the lower Hammersley event list
and its finite-cutoff evolution unchanged.
-/

open Set
namespace ParetoPeeling

/-- The lower coupled evolution is independent of the auxiliary upper
intensity. -/
theorem hammersleyCoupledLower_evolve_independent_upper
    (Z : Set Plane) (T γ δ₁ δ₂ R : ℝ) (hδ₁ : 0 < δ₁) (hδ₂ : 0 < δ₂) (hR : 0 ≤ R)
    (hE₁ : HammersleyUpdatesLeftFinite (hammersleyCoupledPoissonEvents Z T γ δ₁))
    (hE₂ : HammersleyUpdatesLeftFinite (hammersleyCoupledPoissonEvents Z T γ δ₂))
    (ht₁ : ∀ p ∈ hammersleyCoupledPoissonEvents Z T γ δ₁,
      ∀ q ∈ hammersleyCoupledPoissonEvents Z T γ δ₁, p.1 = q.1 → p = q)
    (ht₂ : ∀ p ∈ hammersleyCoupledPoissonEvents Z T γ δ₂,
      ∀ q ∈ hammersleyCoupledPoissonEvents Z T γ δ₂, p.1 = q.1 → p = q)
    (A : Finset ℝ) :
    hammersleySinkEvolve A ((hammersleyCoupledCloudEvents
      (hammersleyCoupledPoissonEvents Z T γ δ₁) hE₁ ht₁ R).map HammersleyCoupledEvent.lower) =
    hammersleySinkEvolve A ((hammersleyCoupledCloudEvents
      (hammersleyCoupledPoissonEvents Z T γ δ₂) hE₂ ht₂ R).map HammersleyCoupledEvent.lower) := by
  classical
  let F := hammersleyEventPoint '' (Z ∩ planarCoordinateSet (Ioc 0 T) (Ioc (-γ⁻¹) R))
  have hfin : F.Finite := by
    rw [show F = hammersleyLowerEventPoint ''
      (hammersleyCoupledPoissonEvents Z T γ δ₁ ∩ {p | p.2 ≤ R}) from
        hammersleyLowerEventPoint_image Z T R γ δ₁ hδ₁ hR]
    exact (hE₁ R).image hammersleyLowerEventPoint
  let C : FinitePointConfiguration Plane := ⟨hfin.toFinset⟩
  let A' : FinitePointConfiguration ℝ := ⟨A⟩
  have hC : ((C.points : Finset Plane) : Set Plane) =
      hammersleyEventPoint '' (Z ∩ planarCoordinateSet (Ioc 0 T) (Ioc (-γ⁻¹) R)) := by
    exact hfin.coe_toFinset
  have h₁ := hammersleyConfigurationChronologicalEvolve_eq_coupledLower Z T R γ δ₁ hδ₁ hR
    hE₁ ht₁ A' C hC
  have h₂ := hammersleyConfigurationChronologicalEvolve_eq_coupledLower Z T R γ δ₂ hδ₂ hR
    hE₂ ht₂ A' C hC
  exact h₁.symm.trans h₂

/-- An isolated-particle witness can be carried to any other auxiliary
upper rate whose event cloud is regular. -/
theorem HammersleyIsolatedWitness.of_upper_rate
    {Z : Set Plane} {T γ δ₁ δ₂ c : ℝ} (hδ₁ : 0 < δ₁) (hδ₂ : 0 < δ₂)
    (hc : HammersleyIsolatedWitness Z T γ δ₁ c)
    (hE₂ : HammersleyUpdatesLeftFinite (hammersleyCoupledPoissonEvents Z T γ δ₂))
    (ht₂ : ∀ p ∈ hammersleyCoupledPoissonEvents Z T γ δ₂,
      ∀ q ∈ hammersleyCoupledPoissonEvents Z T γ δ₂, p.1 = q.1 → p = q) :
    HammersleyIsolatedWitness Z T γ δ₂ c := by
  obtain ⟨hA, hE₁, ht₁, R, hR, hnot, heq⟩ := hc
  have h₁ := hammersleyCoupledLower_evolve_independent_upper Z T γ δ₁ δ₂ R hδ₁ hδ₂ hR
    hE₁ hE₂ ht₁ ht₂ (hA R).toFinset
  have h₂ := hammersleyCoupledLower_evolve_independent_upper Z T γ δ₁ δ₂ R hδ₁ hδ₂ hR
    hE₁ hE₂ ht₁ ht₂ (insert 0 (hA R).toFinset)
  have h₁' : hammersleyCoupledCloudLower (hammersleyPoissonSources Z γ) hA
      (hammersleyCoupledPoissonEvents Z T γ δ₁) hE₁ ht₁ R =
      hammersleyCoupledCloudLower (hammersleyPoissonSources Z γ) hA
      (hammersleyCoupledPoissonEvents Z T γ δ₂) hE₂ ht₂ R := h₁
  have h₂' : hammersleyCoupledCloudLower (insert 0 (hammersleyPoissonSources Z γ))
      (HammersleyLeftFinite.insert hA 0) (hammersleyCoupledPoissonEvents Z T γ δ₁) hE₁ ht₁ R =
      hammersleyCoupledCloudLower (insert 0 (hammersleyPoissonSources Z γ))
      (HammersleyLeftFinite.insert hA 0) (hammersleyCoupledPoissonEvents Z T γ δ₂) hE₂ ht₂ R := by
    simpa only [hammersleyCoupledCloudLower, HammersleyLeftFinite.insert_toFinset hA 0 R hR] using h₂
  refine ⟨hA, hE₂, ht₂, R, hR, ?_, ?_⟩
  · rwa [← h₁']
  · rw [← h₁', ← h₂']
    exact heq

end ParetoPeeling
