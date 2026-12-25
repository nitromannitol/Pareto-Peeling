import ParetoPeeling.Steps.Sec3.HammersleyStationaryIntervalFamily

/-! # Stationary interval lower bounds for square chains

A finite family of disjoint subcharacteristic stationary intervals gives a
pointwise asymptotic lower bound for the source-free square particle count.
-/

open Set MeasureTheory ProbabilityTheory Filter Topology
namespace ParetoPeeling

/-- Measurable stationary interval counts have their linear limits and their
sum eventually lies below the source-free square particle count. -/
theorem IsPoissonPointProcess.exists_stationary_partition_family
    {Ω : Type*} {ι : Type} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
    {P : Measure Ω} {Z : Ω → Set Plane} (hZ : IsPoissonPointProcess P Z volume)
    (γ l u : ι → ℝ) (hγ : ∀ i, 0 < γ i) (hl : ∀ i, 0 ≤ l i)
    (hlu : ∀ i, l i ≤ u i) (hu : ∀ i, u i ≤ 1)
    (hchar : ∀ i, u i < 1 / (γ i * γ i))
    (hsep : ∀ i j, i ≠ j → u i ≤ l j ∨ u j ≤ l i) :
    ∃ N : ι → ℕ → Ω → ℕ, (∀ i n, Measurable (N i n)) ∧
      (∀ᵐ ω ∂P, Tendsto (fun n : ℕ => ∑ i, (N i n ω : ℝ) / ((n : ℝ) + 1))
        atTop (𝓝 (∑ i, γ i * (u i - l i)))) ∧
      (∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop,
        (∑ i, N i n ω) ≤ hammersleyPoissonCount (Z ω) ((n : ℝ) + 1) ((n : ℝ) + 1)) := by
  classical
  have hex (i : ι) := hZ.exists_stationary_interval_family (γ i) (l i) (u i)
    (hγ i) (hl i) (hlu i) (hu i) (hchar i)
  choose N hN hlim hactual hsub using hex
  refine ⟨N, hN, ?_, ?_⟩
  · filter_upwards [ae_all_iff.2 hlim] with ω hω
    exact tendsto_finsetSum Finset.univ (fun i _ => hω i)
  · have hreg (i : ι) (n : ℕ) : ∀ᵐ ω ∂P,
        HammersleyLeftFinite (hammersleyPoissonSources (Z ω) (γ i)) ∧
        HammersleyLeftFinite (hammersleyPoissonSources (Z ω) (γ i + 1)) ∧
        (HammersleyUpdatesLeftFinite (hammersleyCoupledPoissonEvents (Z ω) ((n : ℝ) + 1) (γ i) (γ i + 1)) ∧
          ∀ p ∈ hammersleyCoupledPoissonEvents (Z ω) ((n : ℝ) + 1) (γ i) (γ i + 1),
            ∀ q ∈ hammersleyCoupledPoissonEvents (Z ω) ((n : ℝ) + 1) (γ i) (γ i + 1), p.1 = q.1 → p = q) := by
      filter_upwards [poisson_hammersleySources_regular P Z hZ (γ i),
        poisson_hammersleySources_regular P Z hZ (γ i + 1),
        poisson_hammersleyCoupledEvents_regular P Z hZ ((n : ℝ) + 1) (γ i) (γ i + 1) (by linarith [hγ i])] with ω ha hb he
      exact ⟨ha.1, hb.1, he⟩
    have hU (n : ℕ) := poisson_hammersleyUpdates_regular P Z hZ ((n : ℝ) + 1)
    filter_upwards [ae_all_iff.2 (fun i => ae_all_iff.2 (hreg i)),
      ae_all_iff.2 hU, ae_all_iff.2 (fun i => ae_all_iff.2 (hactual i)),
      ae_all_iff.2 hsub] with ω hregω hUω hactualω hsubω
    filter_upwards [Filter.eventually_all.2 hsubω] with n hn
    let T : ℝ := (n : ℝ) + 1
    have hT : 0 < T := by dsimp [T]; positivity
    choose hA hB hE htE using fun i => hregω i n
    obtain ⟨hU', htU⟩ := hUω n
    let D := hammersleyCloudTruncated ∅ hammersleyLeftFinite_empty
      (hammersleyPoissonUpdates (Z ω) T) hU' htU T
    let B (i : ι) := hammersleyCoupledCloudLower (hammersleyPoissonSources (Z ω) (γ i)) (hA i)
      (hammersleyCoupledPoissonEvents (Z ω) T (γ i) (γ i + 1)) (hE i) (htE i) T
    have hsep' (i j : ι) (hij : i ≠ j) :
        u i * T ≤ l j * T ∨ u j * T ≤ l i * T := by
      rcases hsep i j hij with h | h
      · exact Or.inl (mul_le_mul_of_nonneg_right h hT.le)
      · exact Or.inr (mul_le_mul_of_nonneg_right h hT.le)
    have hinc (i : ι) : (B i).filter (fun y => l i * T < y ∧ y ≤ u i * T) ⊆ D :=
      hn i (hA i) (hB i) (hE i) (htE i) hU' htU
    have hpart := sum_card_disjoint_interval_subsets_le (α := ℝ) (ι := ι)
      (fun i => l i * T) (fun i => u i * T) D B hsep' hinc
    have hcounts (i : ι) : N i n ω = ((B i).filter (fun y => l i * T < y ∧ y ≤ u i * T)).card :=
      hactualω i n (hA i) (hE i) (htE i)
    have hsum : (∑ i, N i n ω) ≤ D.card := by
      calc
        (∑ i, N i n ω) = ∑ i, ((B i).filter (fun y => l i * T < y ∧ y ≤ u i * T)).card := by
          apply Finset.sum_congr rfl
          intro i _
          exact hcounts i
        _ ≤ D.card := hpart
    have hchain : hammersleyPoissonCount (Z ω) T T = D.card := by
      unfold hammersleyPoissonCount
      dsimp only
      rw [dif_pos ⟨hU', htU⟩]
    rw [hchain]
    exact hsum

end ParetoPeeling
