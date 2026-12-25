import ParetoPeeling.Steps.Sec3.HammersleyTimePrefix

/-! # Time order of ranked coupled discrepancies

Finite-cutoff rank witnesses at two times are ordered when the common
cloud's later update sequence is fresh.
-/

open Set MeasureTheory ProbabilityTheory Filter Topology
namespace ParetoPeeling

/-- Ranked locations at two times are ordered if the later upper cutoff
updates are fresh and the original cloud has distinct time coordinates. -/
theorem HammersleyCoupledRankWitness.time_le
    {Z : Set Plane} {T₁ T₂ γ δ d₁ d₂ : ℝ}
    (hT : T₁ ≤ T₂) (hγδ : γ ≤ δ)
    (hcoord : ∀ x ∈ Z, ∀ y ∈ Z, x 0 = y 0 → x = y)
    (h₁ : HammersleyCoupledRankWitness Z T₁ γ δ
      (Z ∩ hammersleyRemovedSinkStrip γ δ T₁).encard.toNat d₁)
    (h₂ : HammersleyCoupledRankWitness Z T₂ γ δ
      (Z ∩ hammersleyRemovedSinkStrip γ δ T₂).encard.toNat d₂)
    (hfresh : ∀ (R : ℝ) (hB : HammersleyLeftFinite (hammersleyPoissonSources Z δ))
      (hE : HammersleyUpdatesLeftFinite (hammersleyCoupledPoissonEvents Z T₂ γ δ))
      (ht : ∀ p ∈ hammersleyCoupledPoissonEvents Z T₂ γ δ,
        ∀ q ∈ hammersleyCoupledPoissonEvents Z T₂ γ δ, p.1 = q.1 → p = q),
      HammersleySinkEventsFresh (hB R).toFinset
        ((hammersleyCoupledCloudEvents (hammersleyCoupledPoissonEvents Z T₂ γ δ) hE ht R).filterMap
          HammersleyCoupledEvent.upper)) : d₁ ≤ d₂ := by
  classical
  obtain ⟨hA₁, hB₁, hE₁, ht₁, R₁, hR₁, hd₁R, hd₁, hrank₁⟩ := h₁
  obtain ⟨hA₂, hB₂, hE₂, ht₂, R₂, hR₂, hd₂R, _, hrank₂⟩ := h₂
  let R := max R₁ R₂
  have hR : 0 ≤ R := hR₁.trans (le_max_left _ _)
  have hR₁R : R₁ ≤ R := le_max_left _ _
  have hR₂R : R₂ ≤ R := le_max_right _ _
  let D₁ (r : ℝ) := hammersleyCoupledCloudUpper (hammersleyPoissonSources Z δ) hB₁
      (hammersleyCoupledPoissonEvents Z T₁ γ δ) hE₁ ht₁ r \ 
    hammersleyCoupledCloudLower (hammersleyPoissonSources Z γ) hA₁
      (hammersleyCoupledPoissonEvents Z T₁ γ δ) hE₁ ht₁ r
  let D₂ (r : ℝ) := hammersleyCoupledCloudUpper (hammersleyPoissonSources Z δ) hB₁
      (hammersleyCoupledPoissonEvents Z T₂ γ δ) hE₂ ht₂ r \ 
    hammersleyCoupledCloudLower (hammersleyPoissonSources Z γ) hA₁
      (hammersleyCoupledPoissonEvents Z T₂ γ δ) hE₂ ht₂ r
  change d₁ ∈ D₁ R₁ at hd₁
  change ((D₁ R₁).filter (fun y => y ≤ d₁)).card = _ at hrank₁
  change ((D₂ R₂).filter (fun y => y ≤ d₂)).card = _ at hrank₂
  have hd₁' : d₁ ∈ D₁ R := by
    have hh := hammersleyCoupledCloud_discrepancies_filter _ _ hA₁ hB₁ _ hE₁ ht₁ hR₁ hR₁R
    change (D₁ R).filter (fun y => y ≤ R₁) = D₁ R₁ at hh
    rw [← hh] at hd₁
    exact (Finset.mem_filter.mp hd₁).1
  have hrank₁' : ((D₁ R).filter (fun y => y ≤ d₁)).card =
      hammersleyRemovedSinkCount (hammersleyCoupledCloudEvents
        (hammersleyCoupledPoissonEvents Z T₁ γ δ) hE₁ ht₁ R) := by
    rw [hammersleyCoupledCloud_discrepancies_filter_of_le _ _ hA₁ hB₁ _ hE₁ ht₁ hR₁ hR₁R hd₁R,
      hrank₁, hammersleyCoupledCloud_removedSinkCount Z T₁ γ δ R hR hcoord hE₁ ht₁]
  have hrank₂' : ((D₂ R).filter (fun y => y ≤ d₂)).card =
      hammersleyRemovedSinkCount (hammersleyCoupledCloudEvents
        (hammersleyCoupledPoissonEvents Z T₂ γ δ) hE₂ ht₂ R) := by
    rw [hammersleyCoupledCloud_discrepancies_filter_of_le _ _ hA₁ hB₁ _ hE₂ ht₂ hR₂ hR₂R hd₂R,
      hrank₂, hammersleyCoupledCloud_removedSinkCount Z T₂ γ δ R hR hcoord hE₂ ht₂]
  exact hammersleyCoupledCloud_rank_time_monotone Z T₁ T₂ γ δ R hT
    (hammersleyPoissonSources Z γ) (hammersleyPoissonSources Z δ) hA₁ hB₁
    (hammersleyPoissonSources_mono Z hγδ) hE₁ hE₂ ht₁ ht₂ (hfresh R hB₁ hE₂ ht₂)
    d₁ d₂ hd₁' hrank₁' hrank₂'

end ParetoPeeling
