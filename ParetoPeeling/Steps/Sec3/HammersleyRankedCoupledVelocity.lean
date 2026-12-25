import ParetoPeeling.Steps.Sec3.HammersleyRankExistence
import ParetoPeeling.Steps.Sec3.HammersleyAlmostSureFluxSigns

/-! # Velocity of ranked coupled discrepancies

At each integer time, the discrepancy whose rank equals the removed-sink
count has the velocity determined by the stationary flux limit.
-/

open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal ProbabilityTheory
namespace ParetoPeeling

/-- The coupled cloud admits ranked discrepancy locations at integer times
whose normalized positions converge to `1 / (γ * δ)`. When no sink has been
removed, the location is zero. -/
theorem IsPoissonPointProcess.exists_rankedCoupledVelocity
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : Ω → Set Plane}
    (hZ : IsPoissonPointProcess P Z volume) (γ δ : ℝ) (hγ : 0 < γ) (hγδ : γ < δ) :
    ∃ d : ℕ → Ω → ℝ,
      (∀ᵐ ω ∂P, Tendsto (fun n => d n ω / ((n : ℝ) + 1)) atTop (𝓝 (1 / (γ * δ)))) ∧
      ∀ (n : ℕ), ∀ᵐ ω ∂P,
        let k := (Z ω ∩ hammersleyRemovedSinkStrip γ δ ((n : ℝ) + 1)).encard.toNat
        (k = 0 ∧ d n ω = 0) ∨ (0 < k ∧ HammersleyCoupledRankWitness (Z ω) ((n : ℝ) + 1) γ δ k (d n ω)) := by
  classical
  letI : IsProbabilityMeasure P := hZ.isProbabilityMeasure
  have hδ : 0 < δ := hγ.trans hγδ
  obtain ⟨Nγ, Nδ, Sγ, Sδ, _, _, _, _, hNorder, hSorder, hflux, hactual, hsactual⟩ :=
    hZ.exists_coupledRayFlux γ δ hγ hγδ
  have hwitness (n : ℕ) : ∀ᵐ ω ∂P, Sγ n ω ≠ Sδ n ω →
      ∃ a, HammersleyCoupledRankWitness (Z ω) ((n : ℝ) + 1) γ δ (Sγ n ω - Sδ n ω) a := by
    filter_upwards [hZ.ae_exists_coupledRankWitness ((n : ℝ) + 1) γ δ (by positivity) hγ hγδ] with ω hω
    intro hne
    have hk : 0 < Sγ n ω - Sδ n ω := by have := hSorder n ω; omega
    exact hω _ hk
  let d : ℕ → Ω → ℝ := fun n ω =>
    if Sγ n ω = Sδ n ω then 0 else
      if h : ∃ a, HammersleyCoupledRankWitness (Z ω) ((n : ℝ) + 1) γ δ (Sγ n ω - Sδ n ω) a then
        Classical.choose h else 0
  let F : ℚ → ℕ → Ω → ℝ := fun q n ω =>
    ((Nδ q n ω : ℝ) + Sδ n ω - Nγ q n ω - Sγ n ω) / ((n : ℝ) + 1)
  have hsign (q : ℚ) (hq : 0 ≤ (q : ℝ)) : ∀ᵐ ω ∂P, ∀ n : ℕ,
      (d n ω ≤ (q : ℝ) * ((n : ℝ) + 1) → 0 ≤ F q n ω) ∧
      ((q : ℝ) * ((n : ℝ) + 1) < d n ω → F q n ω ≤ 0) := by
    filter_upwards [ae_all_iff.2 hwitness, ae_all_iff.2 (hactual q)] with ω hw hc
    intro n
    have ht : 0 < (n : ℝ) + 1 := by positivity
    have hx : 0 ≤ hammersleyRayPosition q n := hammersleyRayPosition_nonneg q n
    have hxq : hammersleyRayPosition q n = (q : ℝ) * ((n : ℝ) + 1) := by
      simp only [hammersleyRayPosition, max_eq_left hq]
    have hS : Sδ n ω ≤ Sγ n ω := hSorder n ω
    have hN : Nγ q n ω ≤ Nδ q n ω := hNorder q n ω
    by_cases heq : Sγ n ω = Sδ n ω
    · have hd : d n ω = 0 := by simp [d, heq]
      constructor
      · intro _
        apply div_nonneg _ ht.le
        have hn : (Nγ q n ω : ℝ) ≤ Nδ q n ω := by exact_mod_cast hN
        simp only [heq]
        linarith
      · intro hlt
        rw [hd, ← hxq] at hlt
        exact (not_lt_of_ge hx hlt).elim
    · have hex := hw n heq
      have hd : HammersleyCoupledRankWitness (Z ω) ((n : ℝ) + 1) γ δ
          (Sγ n ω - Sδ n ω) (d n ω) := by
        simpa only [d, heq, ↓reduceIte, hex, ↓reduceDIte] using Classical.choose_spec hex
      obtain ⟨hA, hB, hE, hties, R, hR, hdR, _, hrank⟩ := hd
      obtain ⟨hcγ, hcδ⟩ := hc n hA hB hE hties
      have hcut : hammersleyRayPosition q n ≤ hammersleyRayPosition q n + 1 := by linarith
      rw [hammersleyCoupledCloudLower_filter _ _ _ _ _ hx hcut] at hcγ
      rw [hammersleyCoupledCloudUpper_filter _ _ _ _ _ hx hcut] at hcδ
      have hb := hammersleyCoupledCloud_rank_bounds
        (hammersleyPoissonSources (Z ω) γ) (hammersleyPoissonSources (Z ω) δ) hA hB
        (hammersleyPoissonSources_mono (Z ω) hγδ.le)
        (hammersleyCoupledPoissonEvents (Z ω) ((n : ℝ) + 1) γ δ) hE hties
        R (d n ω) (hammersleyRayPosition q n) hR hdR hx (Sγ n ω - Sδ n ω) hrank
      have hsub : ((Sγ n ω - Sδ n ω : ℕ) : ℝ) = (Sγ n ω : ℝ) - Sδ n ω := Nat.cast_sub hS
      constructor
      · intro hle
        have hle' : d n ω ≤ hammersleyRayPosition q n := by rwa [hxq]
        have hnat := hb.1 hle'
        rw [← hcδ, ← hcγ] at hnat
        have hreal : ((Sγ n ω - Sδ n ω : ℕ) : ℝ) ≤ (Nδ q n ω : ℝ) - Nγ q n ω := by
          rw [← Nat.cast_sub hN]
          exact_mod_cast hnat
        apply div_nonneg _ ht.le
        linarith
      · intro hlt
        have hlt' : hammersleyRayPosition q n < d n ω := by rwa [hxq]
        have hnat := hb.2 hlt'
        rw [← hcδ, ← hcγ] at hnat
        have hreal : (Nδ q n ω : ℝ) - Nγ q n ω ≤ ((Sγ n ω - Sδ n ω : ℕ) : ℝ) := by
          rw [← Nat.cast_sub hN]
          exact_mod_cast hnat
        apply div_nonpos_of_nonpos_of_nonneg _ ht.le
        linarith
  have hv : 0 < 1 / (γ * δ) := one_div_pos.mpr (mul_pos hγ hδ)
  have hk : 0 < δ - γ := sub_pos.mpr hγδ
  have hvel : ∀ᵐ ω ∂P, Tendsto (fun n => d n ω / ((n : ℝ) + 1)) atTop (𝓝 (1 / (γ * δ))) := by
    apply ae_tendsto_velocity_of_ae_rational_flux_signs P d (1 / (γ * δ)) (δ - γ) hv hk F hflux
    · intro q hq
      filter_upwards [hsign q hq] with ω hω n
      exact (hω n).1
    · intro q hq
      filter_upwards [hsign q hq] with ω hω n
      exact (hω n).2
  refine ⟨d, hvel, ?_⟩
  intro n
  filter_upwards [hwitness n, hsactual n] with ω hw hs
  by_cases heq : Sγ n ω = Sδ n ω
  · left
    have hk0 : Sγ n ω - Sδ n ω = 0 := by omega
    refine ⟨?_, ?_⟩
    · rw [← hs, hk0]
    · simp [d, heq]
  · right
    have hkpos : 0 < Sγ n ω - Sδ n ω := by have := hSorder n ω; omega
    have hex := hw heq
    have hd : HammersleyCoupledRankWitness (Z ω) ((n : ℝ) + 1) γ δ
        (Sγ n ω - Sδ n ω) (d n ω) := by
      simpa only [d, heq, ↓reduceIte, hex, ↓reduceDIte] using Classical.choose_spec hex
    rw [← hs]
    exact ⟨hkpos, hd⟩

end ParetoPeeling
