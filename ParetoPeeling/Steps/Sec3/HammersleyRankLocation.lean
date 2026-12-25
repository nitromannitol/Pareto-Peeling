import ParetoPeeling.Steps.Sec3.HammersleyMonotoneRankedVelocity

/-! # Canonical ranked discrepancy locations

The removed-sink count determines a unique ranked discrepancy at each
fixed positive time, with pairwise time order and integer-time velocity.
-/

open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal
namespace ParetoPeeling

/-- The removed-sink-ranked discrepancy, with boundary location zero
before the first removed sink or when no witness exists. -/
noncomputable def hammersleyRankLocation (Z : Set Plane) (T γ δ : ℝ) : ℝ := by
  classical
  let k := (Z ∩ hammersleyRemovedSinkStrip γ δ T).encard.toNat
  exact if k = 0 then 0 else if h : ∃ d, HammersleyCoupledRankWitness Z T γ δ k d then Classical.choose h else 0

/-- At each fixed positive time, the canonical location has the
removed-sink rank, or is zero when no sink has been removed. -/
theorem IsPoissonPointProcess.ae_hammersleyRankLocation_spec
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : Ω → Set Plane}
    (hZ : IsPoissonPointProcess P Z volume) (T γ δ : ℝ)
    (hT : 0 < T) (hγ : 0 < γ) (hγδ : γ < δ) :
    ∀ᵐ ω ∂P,
      let k := (Z ω ∩ hammersleyRemovedSinkStrip γ δ T).encard.toNat
      (k = 0 ∧ hammersleyRankLocation (Z ω) T γ δ = 0) ∨
        (0 < k ∧ HammersleyCoupledRankWitness (Z ω) T γ δ k (hammersleyRankLocation (Z ω) T γ δ)) := by
  classical
  filter_upwards [hZ.ae_exists_coupledRankWitness T γ δ hT hγ hγδ] with ω hω
  let k := (Z ω ∩ hammersleyRemovedSinkStrip γ δ T).encard.toNat
  by_cases hk : k = 0
  · left
    refine ⟨hk, ?_⟩
    unfold hammersleyRankLocation
    change (if k = 0 then 0 else if h : ∃ d, HammersleyCoupledRankWitness (Z ω) T γ δ k d then Classical.choose h else 0) = 0
    simp only [hk, ↓reduceIte]
  · right
    have hk' : 0 < k := Nat.pos_of_ne_zero hk
    have hex := hω k hk'
    refine ⟨hk', ?_⟩
    unfold hammersleyRankLocation
    change HammersleyCoupledRankWitness (Z ω) T γ δ k
      (if k = 0 then 0 else if h : ∃ d, HammersleyCoupledRankWitness (Z ω) T γ δ k d then Classical.choose h else 0)
    simpa only [hk, ↓reduceIte, hex, ↓reduceDIte] using Classical.choose_spec hex

/-- At any two fixed positive times, canonical ranked locations are ordered
almost surely. -/
theorem IsPoissonPointProcess.ae_hammersleyRankLocation_mono
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : Ω → Set Plane}
    (hZ : IsPoissonPointProcess P Z volume) (T₁ T₂ γ δ : ℝ)
    (hT₁ : 0 < T₁) (hT : T₁ ≤ T₂) (hγ : 0 < γ) (hγδ : γ < δ) :
    ∀ᵐ ω ∂P, hammersleyRankLocation (Z ω) T₁ γ δ ≤ hammersleyRankLocation (Z ω) T₂ γ δ := by
  have hT₂ : 0 < T₂ := hT₁.trans_le hT
  have hδ : 0 < δ := hγ.trans hγδ
  have hcoord := prop31NoTiesStep_holds Ω P Z volume hZ (by
    intro K hK
    refine ⟨1, fun B hB hBK => ?_⟩
    simp)
  filter_upwards [hZ.ae_hammersleyRankLocation_spec T₁ γ δ hT₁ hγ hγδ,
    hZ.ae_hammersleyRankLocation_spec T₂ γ δ hT₂ hγ hγδ,
    hZ.ae_removedSinkCount_mono_time γ δ T₁ T₂ hT, hcoord] with ω h₁ h₂ hcount hc
  have htime : ∀ x ∈ Z ω, ∀ y ∈ Z ω, x 0 = y 0 → x = y :=
    fun x hx y hy he => hc x hx y hy (Or.inl he)
  have hspace : ∀ x ∈ Z ω, ∀ y ∈ Z ω, x 1 = y 1 → x = y :=
    fun x hx y hy he => hc x hx y hy (Or.inr he)
  rcases h₁ with ⟨hk₁, hd₁⟩ | ⟨hk₁, hd₁⟩
  · rcases h₂ with ⟨_, hd₂⟩ | ⟨_, hd₂⟩
    · rw [hd₁, hd₂]
    · rw [hd₁]
      exact (hd₂.pos hδ).le
  · rcases h₂ with ⟨hk₂, _⟩ | ⟨_, hd₂⟩
    · omega
    · exact HammersleyCoupledRankWitness.time_le_of_distinct_coordinates hT hγ hγδ.le
        htime hspace hd₁ hd₂

/-- The canonical ranked locations have the stationary discrepancy
velocity along integer times. -/
theorem IsPoissonPointProcess.ae_hammersleyRankLocation_velocity
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : Ω → Set Plane}
    (hZ : IsPoissonPointProcess P Z volume) (γ δ : ℝ) (hγ : 0 < γ) (hγδ : γ < δ) :
    ∀ᵐ ω ∂P, Tendsto (fun (n : ℕ) => hammersleyRankLocation (Z ω) ((n : ℝ) + 1) γ δ /
      ((n : ℝ) + 1)) atTop (𝓝 (1 / (γ * δ))) := by
  apply hZ.ae_rankedCoupledVelocity_of_witness γ δ hγ hγδ
    (fun n ω => hammersleyRankLocation (Z ω) ((n : ℝ) + 1) γ δ)
  intro n
  exact hZ.ae_hammersleyRankLocation_spec ((n : ℝ) + 1) γ δ (by positivity) hγ hγδ

end ParetoPeeling
