import ParetoPeeling.Steps.Sec3.HammersleyLowerRateIndependence
import ParetoPeeling.Steps.Sec3.HammersleyVelocityInterpolation

/-! # Lower velocity bounds for the isolated particle

The ranked discrepancy bounds the isolated particle from the left, independently
of the auxiliary upper intensity used to construct the coupling.
-/

open Set MeasureTheory ProbabilityTheory Filter Topology
namespace ParetoPeeling

/-- A canonical isolated location, using an arbitrary fixed upper intensity. -/
noncomputable def hammersleyIsolatedLocation (Z : Set Plane) (T γ : ℝ) : ℝ := by
  classical
  exact if h : ∃ c, HammersleyIsolatedWitness Z T γ (γ + 1) c then Classical.choose h else 0

/-- At a fixed positive time, the canonical location is an isolated witness
almost surely. -/
theorem IsPoissonPointProcess.ae_hammersleyIsolatedLocation_spec
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : Ω → Set Plane}
    (hZ : IsPoissonPointProcess P Z volume) (T γ : ℝ) (hT : 0 < T) (hγ : 0 < γ) :
    ∀ᵐ ω ∂P, HammersleyIsolatedWitness (Z ω) T γ (γ + 1)
      (hammersleyIsolatedLocation (Z ω) T γ) := by
  classical
  filter_upwards [hZ.ae_exists_isolatedWitness T γ (γ + 1) hT hγ (by linarith)] with ω hω
  unfold hammersleyIsolatedLocation
  simpa only [hω, ↓reduceDIte] using Classical.choose_spec hω

/-- Along any prescribed divergent time sequence, the ranked discrepancy
is eventually to the left of the canonical isolated particle almost surely. -/
theorem IsPoissonPointProcess.ae_rankLocation_le_isolated_sequence
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : Ω → Set Plane}
    (hZ : IsPoissonPointProcess P Z volume) (γ δ : ℝ) (hγ : 0 < γ) (hγδ : γ < δ)
    (t : ℕ → ℝ) (ht : Tendsto t atTop atTop) :
    ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop,
      hammersleyRankLocation (Z ω) (t n) γ δ ≤ hammersleyIsolatedLocation (Z ω) (t n) γ := by
  have hRank (n : ℕ) : ∀ᵐ ω ∂P, 0 < t n →
      let k := (Z ω ∩ hammersleyRemovedSinkStrip γ δ (t n)).encard.toNat
      (k = 0 ∧ hammersleyRankLocation (Z ω) (t n) γ δ = 0) ∨
        (0 < k ∧ HammersleyCoupledRankWitness (Z ω) (t n) γ δ k
          (hammersleyRankLocation (Z ω) (t n) γ δ)) := by
    by_cases hn : 0 < t n
    · filter_upwards [hZ.ae_hammersleyRankLocation_spec (t n) γ δ hn hγ hγδ] with ω h _
      exact h
    · exact Filter.Eventually.of_forall fun _ h => (hn h).elim
  have hIso (n : ℕ) : ∀ᵐ ω ∂P, 0 < t n →
      HammersleyIsolatedWitness (Z ω) (t n) γ (γ + 1)
        (hammersleyIsolatedLocation (Z ω) (t n) γ) := by
    by_cases hn : 0 < t n
    · filter_upwards [hZ.ae_hammersleyIsolatedLocation_spec (t n) γ hn hγ] with ω h _
      exact h
    · exact Filter.Eventually.of_forall fun _ h => (hn h).elim
  have hcoord := prop31NoTiesStep_holds Ω P Z volume hZ (by
    intro K hK
    refine ⟨1, fun B hB hBK => ?_⟩
    simp)
  have hv : 0 < 1 / (γ * δ) := one_div_pos.mpr (mul_pos hγ (hγ.trans hγδ))
  filter_upwards [ae_all_iff.2 hRank, ae_all_iff.2 hIso, hcoord,
    hZ.ae_hammersleyRankLocation_velocity_sequence γ δ hγ hγδ t ht] with ω hr hi hc hvel
  have htime : ∀ x ∈ Z ω, ∀ y ∈ Z ω, x 0 = y 0 → x = y :=
    fun x hx y hy he => hc x hx y hy (Or.inl he)
  have hspace : ∀ x ∈ Z ω, ∀ y ∈ Z ω, x 1 = y 1 → x = y :=
    fun x hx y hy he => hc x hx y hy (Or.inr he)
  have hpositive : ∀ᶠ n : ℕ in atTop,
      0 < hammersleyRankLocation (Z ω) (t n) γ δ / t n :=
    (tendsto_order.1 hvel).1 0 hv
  filter_upwards [ht.eventually (eventually_gt_atTop (0 : ℝ)), hpositive] with n hn hp
  have hdpos : 0 < hammersleyRankLocation (Z ω) (t n) γ δ :=
    (div_pos_iff_of_pos_right hn).mp hp
  rcases hr n hn with ⟨_, hd⟩ | ⟨_, hd⟩
  · rw [hd] at hdpos
    exact (lt_irrefl (0 : ℝ) hdpos).elim
  · have hiso := hi n hn
    obtain ⟨_, _, hE, htie, _, _, _, _, _⟩ := hd
    have hd' := hr n hn
    have hiso' := hiso.of_upper_rate (by linarith : 0 < γ + 1) (hγ.trans hγδ) hE htie
    rcases hd' with ⟨_, hz⟩ | ⟨_, hw⟩
    · rw [hz] at hdpos
      exact (lt_irrefl (0 : ℝ) hdpos).elim
    · exact hw.le_isolated hγ hγδ.le htime hspace hiso'

/-- Every slope below the ranked discrepancy velocity is eventually below
the isolated particle along a prescribed divergent time sequence. -/
theorem IsPoissonPointProcess.ae_isolated_above_ranked_slope
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : Ω → Set Plane}
    (hZ : IsPoissonPointProcess P Z volume) (γ δ a : ℝ) (hγ : 0 < γ) (hγδ : γ < δ)
    (ha : a < 1 / (γ * δ)) (t : ℕ → ℝ) (ht : Tendsto t atTop atTop) :
    ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop,
      a * t n < hammersleyIsolatedLocation (Z ω) (t n) γ := by
  filter_upwards [hZ.ae_rankLocation_le_isolated_sequence γ δ hγ hγδ t ht,
    hZ.ae_hammersleyRankLocation_velocity_sequence γ δ hγ hγδ t ht] with ω hle hv
  have hlarge := (tendsto_order.1 hv).1 a ha
  filter_upwards [hle, hlarge, ht.eventually (eventually_gt_atTop (0 : ℝ))] with n hle hn htpos
  have h := (lt_div_iff₀ htpos).mp hn
  linarith

/-- A slope strictly below the characteristic velocity is below a ranked
velocity for some strictly larger source intensity. -/
theorem exists_ranked_velocity_above (γ a : ℝ) (hγ : 0 < γ) (ha : a < 1 / (γ * γ)) :
    ∃ δ : ℝ, γ < δ ∧ a < 1 / (γ * δ) := by
  have hc : ContinuousAt (fun δ : ℝ => 1 / (γ * δ)) γ := by
    fun_prop (disch := positivity)
  have hnear : ∀ᶠ δ : ℝ in 𝓝 γ, a < 1 / (γ * δ) := (tendsto_order.1 hc).1 a ha
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hnear
  refine ⟨γ + ε / 2, by linarith, hball ?_⟩
  rw [Real.dist_eq]
  have hhalf : 0 < ε / 2 := by linarith
  rw [show γ + ε / 2 - γ = ε / 2 by ring, abs_of_pos hhalf]
  linarith

/-- Every slope below the characteristic velocity eventually lies below the
isolated particle along any prescribed divergent time sequence. -/
theorem IsPoissonPointProcess.ae_isolated_above_characteristic_slope
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : Ω → Set Plane}
    (hZ : IsPoissonPointProcess P Z volume) (γ a : ℝ) (hγ : 0 < γ)
    (ha : a < 1 / (γ * γ)) (t : ℕ → ℝ) (ht : Tendsto t atTop atTop) :
    ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop,
      a * t n < hammersleyIsolatedLocation (Z ω) (t n) γ := by
  obtain ⟨δ, hγδ, haδ⟩ := exists_ranked_velocity_above γ a hγ ha
  exact hZ.ae_isolated_above_ranked_slope γ δ a hγ hγδ haδ t ht

end ParetoPeeling
