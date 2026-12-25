import ParetoPeeling.Steps.Sec3.HammersleyCoupledCloudSinks
import ParetoPeeling.Steps.Sec3.HammersleyCoupledHalfLine
import ParetoPeeling.Steps.Sec3.HammersleyPoissonSources

/-! # Coupled Poisson Hammersley evolutions

A single planar Poisson cloud yields nested source particles and a common
space-time cloud with shared and removed sinks, hence two coupled half-line
particle evolutions.
-/

open Set MeasureTheory Filter
namespace ParetoPeeling

/-- For every finite time, one planar Poisson cloud almost surely gives
nested left-locally-finite coupled Hammersley evolutions. At every
nonnegative cutoff, the number of removed sink events is the point count
in the removed-sink strip. -/
theorem poisson_hammersleyCoupling_exists {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (Z : Ω → Set Plane) (hZ : IsPoissonPointProcess P Z volume)
    (T γ δ : ℝ) (hγδ : γ ≤ δ) (hδ : 0 < δ) :
    ∀ᵐ ω ∂P,
      ∃ (hA : HammersleyLeftFinite (hammersleyPoissonSources (Z ω) γ))
        (hB : HammersleyLeftFinite (hammersleyPoissonSources (Z ω) δ))
        (hE : HammersleyUpdatesLeftFinite (hammersleyCoupledPoissonEvents (Z ω) T γ δ))
        (hties : ∀ p ∈ hammersleyCoupledPoissonEvents (Z ω) T γ δ,
          ∀ q ∈ hammersleyCoupledPoissonEvents (Z ω) T γ δ, p.1 = q.1 → p = q),
        HammersleyLeftFinite (hammersleyCoupledHalfLineLower
          (hammersleyPoissonSources (Z ω) γ) hA (hammersleyCoupledPoissonEvents (Z ω) T γ δ) hE hties) ∧
        HammersleyLeftFinite (hammersleyCoupledHalfLineUpper
          (hammersleyPoissonSources (Z ω) δ) hB (hammersleyCoupledPoissonEvents (Z ω) T γ δ) hE hties) ∧
        hammersleyCoupledHalfLineLower (hammersleyPoissonSources (Z ω) γ) hA
          (hammersleyCoupledPoissonEvents (Z ω) T γ δ) hE hties ⊆
        hammersleyCoupledHalfLineUpper (hammersleyPoissonSources (Z ω) δ) hB
          (hammersleyCoupledPoissonEvents (Z ω) T γ δ) hE hties ∧
        ∀ r, 0 ≤ r → hammersleyRemovedSinkCount
          (hammersleyCoupledCloudEvents (hammersleyCoupledPoissonEvents (Z ω) T γ δ) hE hties r) =
            (Z ω ∩ hammersleyRemovedSinkStrip γ δ T).encard.toNat := by
  have hcoord := prop31NoTiesStep_holds Ω P Z volume hZ (by
    intro K hK
    refine ⟨1, fun B hB hBK => ?_⟩
    simp)
  filter_upwards [poisson_hammersleySources_regular P Z hZ γ,
    poisson_hammersleySources_regular P Z hZ δ,
    poisson_hammersleyCoupledEvents_regular P Z hZ T γ δ hδ, hcoord] with ω hA hB hE ht
  refine ⟨hA.1, hB.1, hE.1, hE.2, ?_⟩
  have hfin := hammersleyCoupledHalfLine_leftFinite
    (hammersleyPoissonSources (Z ω) γ) (hammersleyPoissonSources (Z ω) δ)
    hA.1 hB.1 (hammersleyCoupledPoissonEvents (Z ω) T γ δ) hE.1 hE.2
  refine ⟨hfin.1, hfin.2, ?_, ?_⟩
  · exact hammersleyCoupledHalfLine_mono _ _ hA.1 hB.1
      (hammersleyPoissonSources_mono (Z ω) hγδ) _ hE.1 hE.2
  · intro r hr
    exact hammersleyCoupledCloud_removedSinkCount (Z ω) T γ δ r hr
      (fun x hx y hy he => ht x hx y hy (Or.inl he)) hE.1 hE.2

end ParetoPeeling
