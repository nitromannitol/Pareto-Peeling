import ParetoPeeling.Steps.Corrected.GeneralInfWitness

/-! # Quadratic inf-convolution of a lower semicontinuous function -/

open Set

namespace ParetoPeeling

/-- Quadratic inf-convolution in displacement coordinates. -/
noncomputable def generalInfConvolution (b : Plane → ℝ) (ε : ℝ) (x : Plane) : ℝ :=
  sInf (Set.range fun q : Plane => b (x - q) + ‖q‖ ^ 2 / (2 * ε))

/-- Nonnegative functions have nonnegative inf-convolution, bounded above by
the original function. -/
theorem generalInfConvolution_bounds {b : Plane → ℝ} (hb : ∀ x, 0 ≤ b x)
    {ε : ℝ} (hε : 0 < ε) (x : Plane) :
    0 ≤ generalInfConvolution b ε x ∧ generalInfConvolution b ε x ≤ b x := by
  have hl : BddBelow (Set.range fun q : Plane => b (x - q) + ‖q‖ ^ 2 / (2 * ε)) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨q, rfl⟩
    have := hb (x - q)
    positivity
  constructor
  · apply le_csInf (Set.range_nonempty _)
    rintro _ ⟨q, rfl⟩
    have := hb (x - q)
    positivity
  · exact (csInf_le hl (Set.mem_range_self (0 : Plane))).trans (by simp)

/-- A lower semicontinuous nonnegative function has a minimizer in the
quadratic inf-convolution at every point. -/
theorem generalInfConvolution_exists_minimizer {b : Plane → ℝ}
    (hb : ∀ x, 0 ≤ b x) (hlsc : LowerSemicontinuous b)
    {ε : ℝ} (hε : 0 < ε) (x : Plane) :
    ∃ q : Plane, generalInfConvolution b ε x = b (x - q) + ‖q‖ ^ 2 / (2 * ε) := by
  let g : Plane → ℝ := fun q => b (x - q) + ‖q‖ ^ 2 / (2 * ε)
  let R : ℝ := 2 * ε * b x + 1
  have hR : 1 ≤ R := by dsimp [R]; have := hb x; nlinarith
  have hg : LowerSemicontinuous g := by
    have hb' : LowerSemicontinuous (fun q : Plane => b (x - q)) :=
      hlsc.comp (continuous_const.sub continuous_id)
    have hc : Continuous (fun q : Plane => ‖q‖ ^ 2 / (2 * ε)) :=
      (continuous_norm.pow 2).div_const _
    exact hb'.add hc.lowerSemicontinuous
  have h0 : (0 : Plane) ∈ Metric.closedBall 0 R := by
    simpa using (show (0 : ℝ) ≤ R by linarith)
  obtain ⟨q, hq, hmin⟩ := (hg.lowerSemicontinuousOn _).exists_isMinOn ⟨0, h0⟩
    (isCompact_closedBall 0 R)
  have hq0 : g q ≤ b x := by
    have := hmin h0
    simpa [g] using this
  have hglobal : ∀ z, g q ≤ g z := by
    intro z
    by_cases hz : z ∈ Metric.closedBall 0 R
    · exact hmin hz
    · have hzR : R < ‖z‖ := by simpa [Metric.mem_closedBall, dist_zero_right, not_le] using hz
      have hpos : 0 < 2 * ε := by positivity
      have hzsq : 2 * ε * b x ≤ ‖z‖ ^ 2 := by
        have := hb x
        dsimp [R] at hzR
        nlinarith [sq_nonneg (‖z‖ - 1)]
      have hzcost : b x ≤ ‖z‖ ^ 2 / (2 * ε) := (le_div_iff₀ hpos).2 (by nlinarith)
      have hbz := hb (x - z)
      dsimp [g]
      linarith
  refine ⟨q, ?_⟩
  unfold generalInfConvolution
  apply le_antisymm
  · exact csInf_le ⟨g q, by rintro _ ⟨z, rfl⟩; exact hglobal z⟩ (Set.mem_range_self q)
  · exact le_csInf (Set.range_nonempty _) (by rintro _ ⟨z, rfl⟩; exact hglobal z)

/-- Every minimizing displacement is bounded in terms of the original value. -/
theorem generalInfConvolution_minimizer_sq_le {b : Plane → ℝ}
    (hb : ∀ x, 0 ≤ b x) {ε : ℝ} (hε : 0 < ε) {x q : Plane}
    (hq : generalInfConvolution b ε x = b (x - q) + ‖q‖ ^ 2 / (2 * ε)) :
    ‖q‖ ^ 2 ≤ 2 * ε * b x := by
  have hu := (generalInfConvolution_bounds hb hε x).2
  have hp : 0 < 2 * ε := by positivity
  have hqcost : ‖q‖ ^ 2 / (2 * ε) ≤ b x := by
    rw [hq] at hu
    have := hb (x - q)
    linarith
  have := (div_le_iff₀ hp).mp hqcost
  nlinarith

/-- The quadratic centered at any competitor is a global upper support for the
inf-convolution. -/
theorem generalInfConvolution_le_competitor {b : Plane → ℝ}
    (hb : ∀ x, 0 ≤ b x) {ε : ℝ} (hε : 0 < ε) (x q : Plane) :
    generalInfConvolution b ε x ≤ b (x - q) + ‖q‖ ^ 2 / (2 * ε) := by
  unfold generalInfConvolution
  apply csInf_le _ (Set.mem_range_self q)
  refine ⟨0, ?_⟩
  rintro _ ⟨z, rfl⟩
  have := hb (x - z)
  positivity

/-- Quadratic inf-convolution retains the finite-witness condition. -/
theorem generalInfConvolution_hasFiniteWitnessProperty {φ : PlanarNorm} {b : Plane → ℝ}
    (hfw : HasFiniteWitnessProperty φ b) (hb : ∀ x, 0 ≤ b x)
    {ε : ℝ} (hε : 0 < ε) :
    HasFiniteWitnessProperty φ (generalInfConvolution b ε) :=
  hasFiniteWitnessProperty_infConvolution hfw hb hε

/-- A lower contact transfers to the original function at a minimizing point. -/
theorem generalInfConvolution_touchesFromBelow {b ψ : Plane → ℝ}
    (hb : ∀ x, 0 ≤ b x) {ε : ℝ} (hε : 0 < ε) {x q : Plane}
    (hq : generalInfConvolution b ε x = b (x - q) + ‖q‖ ^ 2 / (2 * ε))
    (ht : TouchesFromBelow ψ (generalInfConvolution b ε) x) :
    TouchesFromBelow (fun z => ψ (z + q) - ‖q‖ ^ 2 / (2 * ε)) b (x - q) := by
  obtain ⟨r, hr, hle, heq⟩ := ht
  refine ⟨r, hr, ?_, ?_⟩
  · intro z hz
    have hz' : z + q ∈ Metric.closedBall x r := by
      rw [Metric.mem_closedBall, dist_eq_norm] at hz ⊢
      convert hz using 1; congr 1; abel
    have hh := hle (z + q) hz'
    have hu := generalInfConvolution_le_competitor hb hε (z + q) q
    have he : z + q - q = z := by abel
    rw [he] at hu
    linarith
  · have he : x - q + q = x := by abel
    dsimp
    rw [he, heq, hq]
    ring

end ParetoPeeling
