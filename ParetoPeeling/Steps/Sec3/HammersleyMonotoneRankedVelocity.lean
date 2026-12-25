import ParetoPeeling.Steps.Sec3.HammersleyCoupledFresh

/-! # Monotone ranked discrepancy velocity

The removed-sink-ranked discrepancy has a nondecreasing position at
integer times and the velocity of the stationary coupling.
-/

open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal
namespace ParetoPeeling

/-- The cloud admits nondecreasing integer-time ranked discrepancy locations
with almost-sure velocity `1 / (γ * δ)`. -/
theorem IsPoissonPointProcess.exists_monotoneRankedCoupledVelocity
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : Ω → Set Plane}
    (hZ : IsPoissonPointProcess P Z volume) (γ δ : ℝ) (hγ : 0 < γ) (hγδ : γ < δ) :
    ∃ d : ℕ → Ω → ℝ,
      (∀ᵐ ω ∂P, Tendsto (fun n => d n ω / ((n : ℝ) + 1)) atTop (𝓝 (1 / (γ * δ)))) ∧
      (∀ᵐ ω ∂P, Monotone (fun n => d n ω)) ∧
      ∀ (n : ℕ), ∀ᵐ ω ∂P,
        let k := (Z ω ∩ hammersleyRemovedSinkStrip γ δ ((n : ℝ) + 1)).encard.toNat
        (k = 0 ∧ d n ω = 0) ∨ (0 < k ∧ HammersleyCoupledRankWitness (Z ω) ((n : ℝ) + 1) γ δ k (d n ω)) := by
  obtain ⟨d, hvel, hrep⟩ := hZ.exists_rankedCoupledVelocity γ δ hγ hγδ
  have hδ : 0 < δ := hγ.trans hγδ
  have hcoord := prop31NoTiesStep_holds Ω P Z volume hZ (by
    intro K hK
    refine ⟨1, fun B hB hBK => ?_⟩
    simp)
  have hcounts (n m : ℕ) : ∀ᵐ ω ∂P, n ≤ m →
      (Z ω ∩ hammersleyRemovedSinkStrip γ δ ((n : ℝ) + 1)).encard.toNat ≤
        (Z ω ∩ hammersleyRemovedSinkStrip γ δ ((m : ℝ) + 1)).encard.toNat := by
    by_cases hnm : n ≤ m
    · have hnm' : (n : ℝ) + 1 ≤ (m : ℝ) + 1 := by
        have hcast : (n : ℝ) ≤ m := by exact_mod_cast hnm
        linarith
      filter_upwards [hZ.ae_removedSinkCount_mono_time γ δ ((n : ℝ) + 1) ((m : ℝ) + 1) hnm'] with ω hω _
      exact hω
    · exact Filter.Eventually.of_forall fun _ h => (hnm h).elim
  have hmon : ∀ᵐ ω ∂P, Monotone (fun n => d n ω) := by
    filter_upwards [ae_all_iff.2 hrep, hcoord, ae_all_iff.2 (fun n => ae_all_iff.2 (hcounts n))] with ω hr hc hn
    intro n m hnm
    change d n ω ≤ d m ω
    have htime : ∀ x ∈ Z ω, ∀ y ∈ Z ω, x 0 = y 0 → x = y :=
      fun x hx y hy he => hc x hx y hy (Or.inl he)
    have hspace : ∀ x ∈ Z ω, ∀ y ∈ Z ω, x 1 = y 1 → x = y :=
      fun x hx y hy he => hc x hx y hy (Or.inr he)
    have hnm' : (n : ℝ) + 1 ≤ (m : ℝ) + 1 := by
      have hcast : (n : ℝ) ≤ m := by exact_mod_cast hnm
      linarith
    rcases hr n with ⟨hk₁, hd₁⟩ | ⟨hk₁, hd₁⟩
    · rcases hr m with ⟨_, hd₂⟩ | ⟨_, hd₂⟩
      · rw [hd₁, hd₂]
      · rw [hd₁]
        exact (hd₂.pos hδ).le
    · rcases hr m with ⟨hk₂, _⟩ | ⟨_, hd₂⟩
      · have hle := hn n m hnm
        omega
      · exact HammersleyCoupledRankWitness.time_le_of_distinct_coordinates hnm' hγ hγδ.le
          htime hspace hd₁ hd₂
  exact ⟨d, hvel, hmon, hrep⟩

end ParetoPeeling
