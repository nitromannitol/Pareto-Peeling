import ParetoPeeling.Steps.Thm81.LowerViscosityZeroStatement
import ParetoPeeling.Proofs.Thm81.LowerViscosityZeroCore
import ParetoPeeling.Proofs.Thm81.MovingIntervalAuxProofL5
import ParetoPeeling.Steps.Thm81.PrismDenseGrowth
import ParetoPeeling.Steps.Thm81.BoundaryRealLimits
import ParetoPeeling.Steps.Thm81.FiniteCloudEvent

/-! # The zero-gradient case (A0) holds almost surely

`thm81LowerZeroGradientAE_holds` proves the named input `Thm81LowerZeroGradientAE`
(`Steps/Thm81/LowerViscosityZeroStatement.lean`). On the almost-sure event where the dense prism
baseline (`poisson_ae_dense_prism_baseline`, unit thickness and dyadic radii), the real identities of
the lower half-relaxed limit (`poisson_exists_ae_real_peeling_limits_with_boundary`) and the finiteness
of the clouds (`poisson_ae_all_finite_subset`) hold, the deterministic core
`lowerZero_core` applies at every point of `U` where a touching test has zero gradient. -/

open MeasureTheory ProbabilityTheory Filter Set Topology

namespace ParetoPeeling.HigherDim

universe v

theorem thm81LowerZeroGradientAE_holds : Thm81LowerZeroGradientAE.{v} := by
  intro d hd U hU hbd hEff Ω _ P _ X hX
  have hd1 : 1 ≤ d := by omega
  obtain ⟨i, hi⟩ : ∃ i : Fin d, i.val = 0 := ⟨⟨0, by omega⟩, rfl⟩
  obtain ⟨j, hj⟩ : ∃ j : Fin d, j.val = 1 := ⟨⟨1, by omega⟩, rfl⟩
  have hji : j ≠ i := fun h => by
    have := congrArg Fin.val h
    omega
  have hX' : ∀ᶠ n in atTop, IsPoissonPointProcess P (X n) (poissonIntensity U n) :=
    Filter.eventually_atTop.2 ⟨1, fun n hn => hX n hn⟩
  obtain ⟨Cb, hCb, hdense⟩ := poisson_ae_dense_prism_baseline i j hji X
    (fun _ : Unit => (1 : ℝ)) (fun k : ℕ => (1 / 2 : ℝ) ^ k) (fun _ => one_pos)
    (fun _ => le_refl _) (fun k => pow_pos (by norm_num) k) hX'
  obtain ⟨_, _, hreal⟩ := poisson_exists_ae_real_peeling_limits_with_boundary hd hU hbd hEff X hX
  have hfin := poisson_ae_all_finite_subset hU hbd X hX
  filter_upwards [hdense, hreal, hfin] with ω hω hr hf
  obtain ⟨hcEq, -, -⟩ := hr
  intro x0 hx0U ψ hpos hdiff htouch heq hg0
  -- the value of the limit at `x0` is positive, hence `c x0 > 0`
  have hc0 : 0 < (lowerHalfRelaxedLimit (fun n => rescaledHeight linfNorm n (X n ω)) x0).toReal := by
    have h := hcEq x0
    rw [← h] at hpos
    exact EReal.coe_pos.1 hpos
  -- the Taylor radius at zero gradient
  have hκ : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  have hε : 0 < Cb / (6 * ((d : ℝ) + 1)) := by positivity
  obtain ⟨ρ, hρ, hTaylor⟩ :=
    exists_ball_abs_sub_le_of_fderiv_zero hdiff (fderiv_eq_zero_of_gradient_eq_zero hg0) hε
  obtain ⟨r0, hr0, htouch'⟩ := htouch
  obtain ⟨ρU, hρU, hballU⟩ := Metric.isOpen_iff.1 hU x0 hx0U
  -- choose the dyadic radius `R` small enough
  set c0 : ℝ := (lowerHalfRelaxedLimit (fun n => rescaledHeight linfNorm n (X n ω)) x0).toReal
    with hc0def
  set T : ℝ := min (min (min ρ r0) ρU / (2 * ((d : ℝ) + 1))) (c0 / Cb) with hTdef
  have hTpos : 0 < T := by
    apply lt_min
    · apply div_pos
      · exact lt_min (lt_min hρ hr0) hρU
      · positivity
    · exact div_pos hc0 hCb
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hTpos (by norm_num : (1 / 2 : ℝ) < 1)
  set R : ℝ := (1 / 2 : ℝ) ^ k with hRdef
  have hR : 0 < R := pow_pos (by norm_num) k
  have hRT : R < T := hk
  have hRκ : 2 * ((d : ℝ) + 1) * R < min ρ r0 := by
    have h1 : R < min (min ρ r0) ρU / (2 * ((d : ℝ) + 1)) := lt_of_lt_of_le hRT (min_le_left _ _)
    rw [lt_div_iff₀ (by positivity)] at h1
    have h2 : min (min ρ r0) ρU ≤ min ρ r0 := min_le_left _ _
    nlinarith
  have hCbR : Cb * R ≤ c0 := by
    have h1 : R < c0 / Cb := lt_of_lt_of_le hRT (min_le_right _ _)
    rw [lt_div_iff₀ hCb] at h1
    nlinarith
  have hball : ∀ z : Space d, (∀ l, |(z - x0) l| < 2 * R) → z ∈ U := by
    intro z hz
    apply hballU
    rw [Metric.mem_ball, dist_eq_norm]
    have h1 : linfNorm (z - x0) ≤ 2 * R :=
      linfNorm_le_of_forall_abs_le (by linarith) (fun l => (hz l).le)
    have h2 := miAux_norm_le_linfNorm (z - x0)
    have h3 : ((d : ℝ) + 1) * linfNorm (z - x0) ≤ ((d : ℝ) + 1) * (2 * R) :=
      mul_le_mul_of_nonneg_left h1 hκ.le
    have h4 : ((d : ℝ) + 1) * (2 * R) < ρU := by
      have h5 : R < min (min ρ r0) ρU / (2 * ((d : ℝ) + 1)) :=
        lt_of_lt_of_le hRT (min_le_left _ _)
      rw [lt_div_iff₀ (by positivity)] at h5
      have h6 : min (min ρ r0) ρU ≤ ρU := min_le_right _ _
      nlinarith
    linarith
  -- the dense prism baseline at `x0` for this radius
  obtain ⟨a, _, hx0a, hbase⟩ := hω () k x0 hball
  have hfin' : ∀ᶠ n in atTop, (X n ω).Finite :=
    Filter.eventually_atTop.2 ⟨1, fun n hn => (hf n hn).1⟩
  exact lowerZero_core hd1 i j hji (fun n => X n ω)
    (fun y => (lowerHalfRelaxedLimit (fun n => rescaledHeight linfNorm n (X n ω)) y).toReal)
    hcEq x0 ψ heq hc0 r0 htouch' Cb hCb ρ hTaylor R hR hRκ hCbR a hx0a hfin' hbase

end ParetoPeeling.HigherDim
