import ParetoPeeling.Steps.Sec3.HammersleyCoupledRayFlux

/-! # Growth of stationary discrepancy counts

A positive limit for a normalized count difference forces the number of
coupled discrepancies to grow without bound.
-/

open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal ProbabilityTheory
namespace ParetoPeeling

/-- A sequence with a positive linear growth rate eventually exceeds every
fixed bound. -/
theorem eventually_gt_of_normalized_tendsto {f : ℕ → ℝ} {c : ℝ} (hc : 0 < c)
    (hf : Tendsto (fun n => f n / ((n : ℝ) + 1)) atTop (𝓝 c)) (K : ℝ) :
    ∀ᶠ n in atTop, K < f n := by
  have hc2 : 0 < c / 2 := by linarith
  have hnorm : ∀ᶠ n in atTop, c / 2 < f n / ((n : ℝ) + 1) :=
    (tendsto_order.1 hf).1 (c / 2) (by linarith)
  obtain ⟨m, hm⟩ := exists_nat_gt (K / (c / 2))
  have hm' : K < (c / 2) * (m : ℝ) := by simpa only [mul_comm] using (div_lt_iff₀ hc2).mp hm
  filter_upwards [hnorm, eventually_ge_atTop m] with n hn hmn
  have ht : 0 < (n : ℝ) + 1 := by positivity
  have hcast : (m : ℝ) ≤ n := by exact_mod_cast hmn
  have hbound : (c / 2) * ((n : ℝ) + 1) < f n := (lt_div_iff₀ ht).mp hn
  have hnonneg : 0 ≤ (c / 2) * ((n : ℝ) - m) := mul_nonneg hc2.le (sub_nonneg.mpr hcast)
  nlinarith

/-- At every fixed positive time, the number of discrepancies on expanding
rays grows linearly at rate `δ - γ`. The count variables agree almost surely
with the coupled cloud. -/
theorem IsPoissonPointProcess.exists_coupledDiscrepancyGrowth
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : Ω → Set Plane}
    (hZ : IsPoissonPointProcess P Z volume) (T γ δ : ℝ)
    (hT : 0 < T) (hγ : 0 < γ) (hγδ : γ < δ) :
    ∃ Nγ Nδ : ℕ → Ω → ℕ, (∀ n, Measurable (Nγ n)) ∧ (∀ n, Measurable (Nδ n)) ∧
      (∀ n ω, Nγ n ω ≤ Nδ n ω) ∧
      (∀ᵐ ω ∂P, Tendsto (fun n => ((Nδ n ω : ℝ) - Nγ n ω) / ((n : ℝ) + 1))
        atTop (𝓝 (δ - γ))) ∧
      (∀ᵐ ω ∂P, ∀ k : ℕ, ∃ n, k ≤ Nδ n ω - Nγ n ω) ∧
      ∀ (n : ℕ), ∀ᵐ ω ∂P,
        ∀ (hsrcA : HammersleyLeftFinite (hammersleyPoissonSources (Z ω) γ))
          (hsrcB : HammersleyLeftFinite (hammersleyPoissonSources (Z ω) δ))
          (hE : HammersleyUpdatesLeftFinite (hammersleyCoupledPoissonEvents (Z ω) T γ δ))
          (hties : ∀ p ∈ hammersleyCoupledPoissonEvents (Z ω) T γ δ,
            ∀ q ∈ hammersleyCoupledPoissonEvents (Z ω) T γ δ, p.1 = q.1 → p = q),
          Nγ n ω = ((hammersleyCoupledCloudLower (hammersleyPoissonSources (Z ω) γ) hsrcA
              (hammersleyCoupledPoissonEvents (Z ω) T γ δ) hE hties ((n : ℝ) + 2)).filter
                (fun y => y ≤ (n : ℝ) + 1)).card ∧
          Nδ n ω = ((hammersleyCoupledCloudUpper (hammersleyPoissonSources (Z ω) δ) hsrcB
              (hammersleyCoupledPoissonEvents (Z ω) T γ δ) hE hties ((n : ℝ) + 2)).filter
                (fun y => y ≤ (n : ℝ) + 1)).card := by
  classical
  letI : IsProbabilityMeasure P := hZ.isProbabilityMeasure
  have hδ : 0 < δ := hγ.trans hγδ
  have hex (n : ℕ) := hZ.exists_coupledRayCounts T ((n : ℝ) + 1) γ δ hT (by positivity) hγ hγδ.le
  choose Nγ Nδ hmγ hmδ hlγ hlδ hord hactual using hex
  have hlimγ := poisson_normalized_ae_tendsto P Nγ γ hγ.le hmγ hlγ
  have hlimδ := poisson_normalized_ae_tendsto P Nδ δ hδ.le hmδ hlδ
  have hlim : ∀ᵐ ω ∂P, Tendsto (fun n => ((Nδ n ω : ℝ) - Nγ n ω) / ((n : ℝ) + 1))
      atTop (𝓝 (δ - γ)) := by
    filter_upwards [hlimγ, hlimδ] with ω ha hb
    have h := hb.sub ha
    convert h using 1
    funext n
    ring
  have hlarge : ∀ᵐ ω ∂P, ∀ k : ℕ, ∃ n, k ≤ Nδ n ω - Nγ n ω := by
    filter_upwards [hlim] with ω hω
    intro k
    obtain ⟨n, hn⟩ := (eventually_gt_of_normalized_tendsto (sub_pos.mpr hγδ) hω (k : ℝ)).exists
    have hcast : (k : ℝ) < (Nδ n ω - Nγ n ω : ℕ) := by
      rw [Nat.cast_sub (hord n ω)]
      exact hn
    exact ⟨n, (by exact_mod_cast (le_of_lt hcast))⟩
  refine ⟨Nγ, Nδ, hmγ, hmδ, hord, hlim, hlarge, ?_⟩
  intro n
  filter_upwards [hactual n] with ω hω
  intro hsrcA hsrcB hE hties
  have hn : (n : ℝ) + 1 + 1 = (n : ℝ) + 2 := by ring
  simpa only [hn] using hω hsrcA hsrcB hE hties

/-- At a fixed positive time, the common cloud has arbitrarily many ordered
discrepancies on sufficiently large finite rays. -/
theorem IsPoissonPointProcess.ae_coupledDiscrepancies_unbounded
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : Ω → Set Plane}
    (hZ : IsPoissonPointProcess P Z volume) (T γ δ : ℝ)
    (hT : 0 < T) (hγ : 0 < γ) (hγδ : γ < δ) :
    ∀ᵐ ω ∂P, ∀ (hsrcA : HammersleyLeftFinite (hammersleyPoissonSources (Z ω) γ))
      (hsrcB : HammersleyLeftFinite (hammersleyPoissonSources (Z ω) δ))
      (hE : HammersleyUpdatesLeftFinite (hammersleyCoupledPoissonEvents (Z ω) T γ δ))
      (hties : ∀ p ∈ hammersleyCoupledPoissonEvents (Z ω) T γ δ,
        ∀ q ∈ hammersleyCoupledPoissonEvents (Z ω) T γ δ, p.1 = q.1 → p = q)
      (k : ℕ), ∃ n : ℕ,
      k ≤ (((hammersleyCoupledCloudUpper (hammersleyPoissonSources (Z ω) δ) hsrcB
            (hammersleyCoupledPoissonEvents (Z ω) T γ δ) hE hties ((n : ℝ) + 2)) \
          (hammersleyCoupledCloudLower (hammersleyPoissonSources (Z ω) γ) hsrcA
            (hammersleyCoupledPoissonEvents (Z ω) T γ δ) hE hties ((n : ℝ) + 2))).filter
              (fun y => y ≤ (n : ℝ) + 1)).card := by
  classical
  obtain ⟨Nγ, Nδ, _, _, _, _, hlarge, hactual⟩ :=
    hZ.exists_coupledDiscrepancyGrowth T γ δ hT hγ hγδ
  filter_upwards [hlarge, ae_all_iff.2 hactual] with ω hω hcounts
  intro hsrcA hsrcB hE hties k
  obtain ⟨n, hn⟩ := hω k
  obtain ⟨ha, hb⟩ := hcounts n hsrcA hsrcB hE hties
  let A := hammersleyCoupledCloudLower (hammersleyPoissonSources (Z ω) γ) hsrcA
    (hammersleyCoupledPoissonEvents (Z ω) T γ δ) hE hties ((n : ℝ) + 2)
  let B := hammersleyCoupledCloudUpper (hammersleyPoissonSources (Z ω) δ) hsrcB
    (hammersleyCoupledPoissonEvents (Z ω) T γ δ) hE hties ((n : ℝ) + 2)
  have hAB : A ⊆ B := hammersleyCoupledCloud_mono _ _ hsrcA hsrcB
    (hammersleyPoissonSources_mono (Z ω) hγδ.le) _ hE hties _
  have hfilter : A.filter (fun y => y ≤ (n : ℝ) + 1) ⊆
      B.filter (fun y => y ≤ (n : ℝ) + 1) := Finset.filter_subset_filter _ hAB
  have hset : (B \ A).filter (fun y => y ≤ (n : ℝ) + 1) =
      B.filter (fun y => y ≤ (n : ℝ) + 1) \ A.filter (fun y => y ≤ (n : ℝ) + 1) := by
    ext y
    simp only [Finset.mem_sdiff, Finset.mem_filter]
    tauto
  have hcard : ((B \ A).filter (fun y => y ≤ (n : ℝ) + 1)).card = Nδ n ω - Nγ n ω := by
    rw [hset, Finset.card_sdiff_of_subset hfilter, ← hb, ← ha]
  exact ⟨n, by rw [hcard]; exact hn⟩

end ParetoPeeling
