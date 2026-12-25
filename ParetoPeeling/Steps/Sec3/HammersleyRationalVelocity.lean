import ParetoPeeling.Steps.Sec3.HammersleyVelocityInterpolation

/-! # Rational-time discrepancy velocity

The ranked discrepancies are simultaneously ordered and have their limiting
velocity along all positive rational times on one probability-one event.
-/

open Set MeasureTheory ProbabilityTheory Filter Topology
namespace ParetoPeeling

/-- The inclusion of the rationals in the reals tends to infinity. -/
theorem tendsto_ratCast_atTop_real : Tendsto (fun q : ℚ => (q : ℝ)) atTop atTop := by
  apply tendsto_atTop.2
  intro b
  obtain ⟨n, hn⟩ := exists_nat_gt b
  filter_upwards [eventually_ge_atTop (n : ℚ)] with q hq
  have hq' : (n : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  exact hn.le.trans hq'

/-- Rational monotonicity and an integer-time velocity give a velocity limit
along all rational times. -/
theorem tendsto_rat_div_atTop_of_monotone_integer (f : ℝ → ℝ) (v : ℝ)
    (hmono : ∀ p q : ℚ, 0 < p → p ≤ q → f (p : ℝ) ≤ f (q : ℝ))
    (hf : Tendsto (fun n : ℕ => f ((n : ℝ) + 1) / ((n : ℝ) + 1)) atTop (𝓝 v)) :
    Tendsto (fun q : ℚ => f (q : ℝ) / (q : ℝ)) atTop (𝓝 v) := by
  apply Filter.tendsto_of_seq_tendsto
  intro q hq
  have ht : Tendsto (fun n => (q n : ℝ)) atTop atTop := tendsto_ratCast_atTop_real.comp hq
  apply tendsto_div_of_integer_sandwich f v (fun n => (q n : ℝ)) ht hf
  filter_upwards [ht.eventually (eventually_ge_atTop (1 : ℝ))] with n hn
  have hp : 0 < (q n : ℝ) := by linarith
  have hfloor : 1 ≤ ⌊(q n : ℝ)⌋₊ := (Nat.one_le_floor_iff _).mpr hn
  have hfloorpos : (0 : ℚ) < (⌊(q n : ℝ)⌋₊ : ℚ) := by exact_mod_cast hfloor
  have hqpos : (0 : ℚ) < q n := by exact_mod_cast hp
  have hlow : (⌊(q n : ℝ)⌋₊ : ℚ) ≤ q n := by
    exact_mod_cast (Nat.floor_le hp.le)
  have hhigh : q n ≤ (⌊(q n : ℝ)⌋₊ : ℚ) + 1 := by
    exact_mod_cast (Nat.lt_floor_add_one (q n : ℝ)).le
  constructor
  · simpa only [Rat.cast_natCast] using hmono _ _ hfloorpos hlow
  · simpa only [Rat.cast_add, Rat.cast_natCast, Rat.cast_one] using hmono _ _ hqpos hhigh

/-- The canonical locations are ordered simultaneously at all positive
rational times. -/
theorem IsPoissonPointProcess.ae_hammersleyRankLocation_rational_mono
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : Ω → Set Plane}
    (hZ : IsPoissonPointProcess P Z volume) (γ δ : ℝ) (hγ : 0 < γ) (hγδ : γ < δ) :
    ∀ᵐ ω ∂P, ∀ p q : ℚ, 0 < p → p ≤ q →
      hammersleyRankLocation (Z ω) (p : ℝ) γ δ ≤
        hammersleyRankLocation (Z ω) (q : ℝ) γ δ := by
  apply ae_all_iff.2
  intro p
  apply ae_all_iff.2
  intro q
  by_cases hp : 0 < p
  · by_cases hpq : p ≤ q
    · have hp' : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
      have hpq' : (p : ℝ) ≤ (q : ℝ) := by exact_mod_cast hpq
      filter_upwards [hZ.ae_hammersleyRankLocation_mono (p : ℝ) (q : ℝ) γ δ
        hp' hpq' hγ hγδ] with ω h _ _
      exact h
    · exact Filter.Eventually.of_forall fun _ _ h => (hpq h).elim
  · exact Filter.Eventually.of_forall fun _ h => (hp h).elim

/-- On one probability-one event the canonical ranked location is ordered at
all positive rational times and has the rational-time velocity limit. -/
theorem IsPoissonPointProcess.ae_hammersleyRankLocation_rational_velocity
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : Ω → Set Plane}
    (hZ : IsPoissonPointProcess P Z volume) (γ δ : ℝ) (hγ : 0 < γ) (hγδ : γ < δ) :
    ∀ᵐ ω ∂P,
      (∀ p q : ℚ, 0 < p → p ≤ q →
        hammersleyRankLocation (Z ω) (p : ℝ) γ δ ≤
          hammersleyRankLocation (Z ω) (q : ℝ) γ δ) ∧
      Tendsto (fun q : ℚ => hammersleyRankLocation (Z ω) (q : ℝ) γ δ / (q : ℝ))
        atTop (𝓝 (1 / (γ * δ))) := by
  filter_upwards [hZ.ae_hammersleyRankLocation_rational_mono γ δ hγ hγδ,
    hZ.ae_hammersleyRankLocation_velocity γ δ hγ hγδ] with ω hm hv
  constructor
  · exact hm
  · exact tendsto_rat_div_atTop_of_monotone_integer
      (fun t : ℝ => hammersleyRankLocation (Z ω) t γ δ) (1 / (γ * δ)) hm hv

end ParetoPeeling
