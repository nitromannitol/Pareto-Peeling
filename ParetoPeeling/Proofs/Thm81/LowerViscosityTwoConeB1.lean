import ParetoPeeling.Proofs.Thm81.LowerViscosityTwoConeCore
import ParetoPeeling.Proofs.Thm81.LowerViscosityTwoConeTaylor
import ParetoPeeling.Proofs.Thm81.MovingIntervalAuxProofL5
import ParetoPeeling.Steps.Thm81.PrismDenseGrowth
import ParetoPeeling.Steps.Thm81.BoundaryRealLimits
import ParetoPeeling.Steps.Thm81.FiniteCloudEvent

/-! # The thin-prism case holds almost surely (B1)

`twoCone_B1_ae`: for a fixed pair `k ≠ j`, almost surely, a smooth lower test of the lower
half-relaxed limit at a positive point of `U` cannot have a derivative of the form
`c0 (v k - v j)`. The proof applies the dense prism baseline with thickness and width
`r = (1/2)^(m d)`, so that `r^(1/d) = (1/2)^m`, and chooses `m` so that the smallness conditions
of `twoCone_B1_core` hold. -/

open MeasureTheory ProbabilityTheory Filter Set Topology

namespace ParetoPeeling.HigherDim

theorem twoCone_B1_ae {d : ℕ} (hd : 2 ≤ d) (k j : Fin d) (hjk : j ≠ k)
    (U : Set (Space d)) (hU : IsOpen U) (hbd : Bornology.IsBounded U)
    (hEff : IsParetoEfficient linfNorm U)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (X : ℕ → Ω → Set (Space d))
    (hX : ∀ n : ℕ, 1 ≤ n → IsPoissonPointProcess P (X n) (poissonIntensity U n)) :
    ∀ᵐ ω ∂P, ∀ x0 ∈ U, ∀ ψ : Space d → ℝ,
      0 < lowerHalfRelaxedLimit (fun n => rescaledHeight linfNorm n (X n ω)) x0 →
      IsSmoothTestFunctionAt ψ x0 →
      (∃ r > 0, ∀ y ∈ Metric.closedBall x0 r,
        ψ y ≤ (lowerHalfRelaxedLimit (fun n => rescaledHeight linfNorm n (X n ω)) y).toReal) →
      ψ x0 = (lowerHalfRelaxedLimit (fun n => rescaledHeight linfNorm n (X n ω)) x0).toReal →
      ∀ c0 : ℝ, (∀ v : Space d, fderiv ℝ ψ x0 v = c0 * (v k - v j)) → False := by
  have hd1 : 1 ≤ d := by omega
  have hX' : ∀ᶠ n in atTop, IsPoissonPointProcess P (X n) (poissonIntensity U n) :=
    Filter.eventually_atTop.2 ⟨1, fun n hn => hX n hn⟩
  obtain ⟨Cb, hCb, hdense⟩ := poisson_ae_dense_prism_baseline k j hjk X
    (fun m : ℕ => (1 / 2 : ℝ) ^ (m * d)) (fun m : ℕ => (1 / 2 : ℝ) ^ (m * d))
    (fun m => by positivity) (fun m => pow_le_one₀ (by norm_num) (by norm_num))
    (fun m => by positivity) hX'
  obtain ⟨_, _, hreal⟩ := poisson_exists_ae_real_peeling_limits_with_boundary hd hU hbd hEff X hX
  have hfin := poisson_ae_all_finite_subset hU hbd X hX
  filter_upwards [hdense, hreal, hfin] with ω hω hr hf
  obtain ⟨hcEq, -, -⟩ := hr
  intro x0 hx0U ψ hpos hsmooth htouch hψx c0 hthin
  have hc0 : 0 < (lowerHalfRelaxedLimit (fun n => rescaledHeight linfNorm n (X n ω)) x0).toReal := by
    have h := hcEq x0
    rw [← h] at hpos
    exact EReal.coe_pos.1 hpos
  obtain ⟨r0, hr0, htouch'⟩ := htouch
  obtain ⟨L0, ρ0, hρ0, hTay⟩ := taylor_two_of_isSmoothTestFunctionAt hsmooth
  set L : ℝ := max L0 0 with hLdef
  have hL0 : 0 ≤ L := le_max_right _ _
  have hTaylor : ∀ v : Space d, ‖v‖ < ρ0 →
      |ψ (x0 + v) - ψ x0 - fderiv ℝ ψ x0 v| ≤ L * ‖v‖ ^ 2 := by
    intro v hv
    have h2 : L0 * ‖v‖ ^ 2 ≤ L * ‖v‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
    exact (hTay v hv).trans h2
  obtain ⟨ρU, hρU, hballU⟩ := Metric.isOpen_iff.1 hU x0 hx0U
  set κ : ℝ := (d : ℝ) + 1 with hκdef
  have hκ : 0 < κ := by positivity
  set cx : ℝ := (lowerHalfRelaxedLimit (fun n => rescaledHeight linfNorm n (X n ω)) x0).toReal
    with hcxdef
  set C1 : ℝ := 2 * |c0| + L * (2 * κ) ^ 2 with hC1def
  have hC1nn : 0 ≤ C1 := by
    rw [hC1def]
    have h1 := abs_nonneg c0
    have h2 := mul_nonneg hL0 (sq_nonneg (2 * κ))
    linarith only [h1, h2]
  -- the scale `ε0` below which the dyadic radius must lie
  set ε0 : ℝ := min (min (min ρ0 r0) ρU / (2 * κ)) (min (cx / (C1 + Cb)) (Cb / (2 * (C1 + 1))))
    with hε0def
  have hε0pos : 0 < ε0 := by
    apply lt_min
    · apply div_pos
      · exact lt_min (lt_min hρ0 hr0) hρU
      · positivity
    · apply lt_min
      · exact div_pos hc0 (by positivity)
      · exact div_pos hCb (by positivity)
  have hε0a : ε0 ≤ min (min ρ0 r0) ρU / (2 * κ) := min_le_left _ _
  have hε0b : ε0 ≤ cx / (C1 + Cb) := le_trans (min_le_right _ _) (min_le_left _ _)
  have hε0c : ε0 ≤ Cb / (2 * (C1 + 1)) := le_trans (min_le_right _ _) (min_le_right _ _)
  have hε0a2 : 2 * κ * ε0 ≤ min (min ρ0 r0) ρU := by
    have h := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * κ)).1 hε0a
    linarith only [h]
  have hε0b2 : (C1 + Cb) * ε0 ≤ cx := by
    have h := (le_div_iff₀ (by positivity : (0 : ℝ) < C1 + Cb)).1 hε0b
    linarith only [h]
  have hε0c' : ε0 * (2 * (C1 + 1)) ≤ Cb := (le_div_iff₀ (by positivity)).1 hε0c
  have hε0c2 : C1 * ε0 * (2 * (C1 + 1)) ≤ C1 * Cb := by
    calc C1 * ε0 * (2 * (C1 + 1)) = C1 * (ε0 * (2 * (C1 + 1))) := by ring
      _ ≤ C1 * Cb := mul_le_mul_of_nonneg_left hε0c' hC1nn
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hε0pos (by norm_num : (1 / 2 : ℝ) < 1)
  set q : ℝ := (1 / 2 : ℝ) ^ m with hqdef
  have hq0 : 0 < q := by positivity
  have hq1 : q ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  set r : ℝ := (1 / 2 : ℝ) ^ (m * d) with hrdef
  have hr_eq : r = q ^ d := by rw [hrdef, hqdef, pow_mul]
  have hr0' : 0 < r := by positivity
  have hr1 : r ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hrq : r ≤ q := by
    rw [hr_eq]
    exact pow_le_of_le_one hq0.le hq1 (by omega)
  have hrpow : r ^ (1 / (d : ℝ)) = q := by
    rw [hr_eq, one_div]
    exact Real.pow_rpow_inv_natCast hq0.le (by omega)
  have hqε : q < ε0 := hm
  have h2κq : 2 * κ * r ≤ 2 * κ * q := mul_le_mul_of_nonneg_left hrq (by positivity)
  have h2κqε : 2 * κ * q < 2 * κ * ε0 := mul_lt_mul_of_pos_left hqε (by positivity)
  -- the numerical conditions of the core
  have hrT : 2 * κ * r < ρ0 := by
    have h3 : min (min ρ0 r0) ρU ≤ ρ0 := le_trans (min_le_left _ _) (min_le_left _ _)
    linarith only [h2κq, h2κqε, hε0a2, h3]
  have hrt : 2 * κ * r < r0 := by
    have h3 : min (min ρ0 r0) ρU ≤ r0 := le_trans (min_le_left _ _) (min_le_right _ _)
    linarith only [h2κq, h2κqε, hε0a2, h3]
  have hsmallpos : C1 * r ^ 2 + Cb / 2 * r * r ^ (1 / (d : ℝ)) ≤ cx := by
    rw [hrpow]
    have hr2 : r ^ 2 ≤ r := by
      calc r ^ 2 = r * r := sq r
        _ ≤ r * 1 := mul_le_mul_of_nonneg_left hr1 hr0'.le
        _ = r := mul_one r
    have h1 : r ^ 2 ≤ q := hr2.trans hrq
    have h2 : C1 * r ^ 2 ≤ C1 * q := mul_le_mul_of_nonneg_left h1 hC1nn
    have hCbr : Cb / 2 * r ≤ Cb / 2 := mul_le_of_le_one_right (by positivity) hr1
    have h3 : Cb / 2 * r * q ≤ Cb / 2 * q := mul_le_mul_of_nonneg_right hCbr hq0.le
    have h4 : (C1 + Cb) * q ≤ (C1 + Cb) * ε0 :=
      mul_le_mul_of_nonneg_left hqε.le (by positivity)
    linarith only [h2, h3, h4, hε0b2, mul_nonneg hCb.le hq0.le]
  have hcontra : C1 * r ^ 2 < Cb / 2 * r * r ^ (1 / (d : ℝ)) := by
    rw [hrpow]
    have hCq : C1 * q < Cb / 2 := by
      have h1 : C1 * q ≤ C1 * ε0 := mul_le_mul_of_nonneg_left hqε.le hC1nn
      have h2 : C1 * ε0 < Cb / 2 := by
        have h5 : C1 * ε0 * (2 * (C1 + 1)) < Cb / 2 * (2 * (C1 + 1)) := by
          have h6 : Cb / 2 * (2 * (C1 + 1)) = Cb * C1 + Cb := by ring
          rw [h6]
          linarith only [hε0c2, hCb]
        exact lt_of_mul_lt_mul_right h5 (by positivity)
      linarith only [h1, h2]
    have hqd : q ^ d ≤ q ^ 2 := pow_le_pow_of_le_one hq0.le hq1 hd
    have hCr : C1 * r < Cb / 2 * q := by
      rw [hr_eq]
      have h1 : C1 * q ^ d ≤ C1 * q ^ 2 := mul_le_mul_of_nonneg_left hqd hC1nn
      have h2 : C1 * q ^ 2 < Cb / 2 * q := by
        calc C1 * q ^ 2 = C1 * q * q := by ring
          _ < Cb / 2 * q := mul_lt_mul_of_pos_right hCq hq0
      linarith only [h1, h2]
    calc C1 * r ^ 2 = r * (C1 * r) := by ring
      _ < r * (Cb / 2 * q) := mul_lt_mul_of_pos_left hCr hr0'
      _ = Cb / 2 * r * q := by ring
  -- the ball of radius `2 r` about `x0` lies in `U`
  have hball : ∀ z : Space d, (∀ l, |(z - x0) l| < 2 * r) → z ∈ U := by
    intro z hz
    apply hballU
    rw [Metric.mem_ball, dist_eq_norm]
    have h1 : linfNorm (z - x0) ≤ 2 * r :=
      linfNorm_le_of_forall_abs_le (by positivity) (fun l => (hz l).le)
    have h2 := miAux_norm_le_linfNorm (z - x0)
    have h3 : κ * linfNorm (z - x0) ≤ κ * (2 * r) := mul_le_mul_of_nonneg_left h1 hκ.le
    have h7 : min (min ρ0 r0) ρU ≤ ρU := min_le_right _ _
    have h4 : κ * (2 * r) < ρU := by
      have h8 : κ * (2 * r) = 2 * κ * r := by ring
      linarith only [h8, h2κq, h2κqε, hε0a2, h7]
    linarith only [h2, h3, h4]
  obtain ⟨a, _, hx0a, hbase⟩ := hω m m x0 hball
  have hfin' : ∀ᶠ n in atTop, (X n ω).Finite :=
    Filter.eventually_atTop.2 ⟨1, fun n hn => (hf n hn).1⟩
  exact twoCone_B1_core hd1 k j hjk (fun n => X n ω)
    (fun y => (lowerHalfRelaxedLimit (fun n => rescaledHeight linfNorm n (X n ω)) y).toReal)
    hcEq x0 ψ hψx r0 htouch' L ρ0 hL0 hTaylor c0 hthin Cb hCb r hr0' hr1 hrT hrt hsmallpos
    hcontra a hx0a hfin' hbase

end ParetoPeeling.HigherDim
