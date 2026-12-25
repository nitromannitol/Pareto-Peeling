import ParetoPeeling.Proofs.Thm81.LowerViscosityZeroTaylor
import ParetoPeeling.Proofs.Thm81.LowerViscosityZeroLimit
import ParetoPeeling.Proofs.Thm81.MovingIntervalAuxProofL4
import ParetoPeeling.Proofs.Thm81.MovingIntervalAuxProofL5
import ParetoPeeling.Steps.Thm81.LowerHalfRelaxed
import ParetoPeeling.Steps.Thm81.RelaxedRecovery

/-! # Deterministic core of the zero-gradient case (A0)

Suppose a test `ψ` touches the lower half-relaxed limit `c` from below at `x0`, with equal values
`h = c x0 > 0`, and `∇ψ(x0) = 0`. Fix `ε = Cb / (6 κ)` with `κ = d + 1`, where `Cb` is the
constant of the dense prism baseline (`poisson_ae_dense_prism_baseline`). Near `x0`, `ψ ≥ h - ε ‖·‖`.
On the sup-ball `K` of radius `2R` about `x0`, the lower limit exceeds `c' = h - Cb R / 2`
uniformly (eventually). The integer baseline `k_n = ⌊n^{1/d} c'⌋` then sits below every sampled
height in the unit-thickness prism around `x0`, so the prism baseline bounds the heights at the
recovering points `y_m → x0` by `n^{-1/d} k_n + Cb R`. Letting `m → ∞` gives `c' + Cb R ≤ h`,
which is false. -/

open Filter Set Topology

namespace ParetoPeeling.HigherDim

/-- A rescaled height above `c'` bounds the integer floor of `n ^ (1/d) * c'` from below. -/
theorem lowerZero_floor_le_heightReal {d : ℕ} {n : ℕ} (hn : 1 ≤ n) {A : Set (Space d)}
    {z : Space d} {c' : ℝ} (hc' : 0 ≤ c') (hu : c' < rescaledHeight linfNorm n A z) :
    ((⌊(n : ℝ) ^ (1 / (d : ℝ)) * c'⌋₊ : ℕ) : ℝ) ≤ heightReal linfNorm A z := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have he : (0 : ℝ) < (n : ℝ) ^ (1 / (d : ℝ)) := Real.rpow_pos_of_pos hn0 _
  have hinv : (n : ℝ) ^ (1 / (d : ℝ)) * (n : ℝ) ^ (-(1 / (d : ℝ))) = 1 := by
    rw [← Real.rpow_add hn0, add_neg_cancel, Real.rpow_zero]
  have hmul := mul_lt_mul_of_pos_left hu he
  have hres : rescaledHeight linfNorm n A z =
      (n : ℝ) ^ (-(1 / (d : ℝ))) * heightReal linfNorm A z := rfl
  rw [hres] at hmul
  have hH : (n : ℝ) ^ (1 / (d : ℝ)) * ((n : ℝ) ^ (-(1 / (d : ℝ))) * heightReal linfNorm A z) =
      heightReal linfNorm A z := by
    linear_combination heightReal linfNorm A z * hinv
  have hfl : ((⌊(n : ℝ) ^ (1 / (d : ℝ)) * c'⌋₊ : ℕ) : ℝ) ≤ (n : ℝ) ^ (1 / (d : ℝ)) * c' :=
    Nat.floor_le (mul_nonneg he.le hc')
  linarith [hH, hmul, hfl]

/-- **Deterministic core.** Under the baseline of the dense prism at `x0` (for the prism of
radius `R` about `a`), uniform recovery and the zero first derivative, there is no lower test
touching the lower half-relaxed limit at `x0` with positive value. -/
theorem lowerZero_core {d : ℕ} (hd : 1 ≤ d) (i j : Fin d) (hji : j ≠ i)
    (Z : ℕ → Set (Space d)) (c : Space d → ℝ)
    (hc : ∀ y, (c y : EReal) = lowerHalfRelaxedLimit (fun n => rescaledHeight linfNorm n (Z n)) y)
    (x0 : Space d) (ψ : Space d → ℝ) (hψx : ψ x0 = c x0) (hpos : 0 < c x0)
    (r0 : ℝ) (htouch : ∀ y ∈ Metric.closedBall x0 r0, ψ y ≤ c y)
    (Cb : ℝ) (hCb : 0 < Cb) (ρ : ℝ)
    (hTaylor : ∀ y : Space d, dist y x0 < ρ →
      |ψ y - ψ x0| ≤ Cb / (6 * ((d : ℝ) + 1)) * ‖y - x0‖)
    (R : ℝ) (hR : 0 < R) (hRsmall : 2 * ((d : ℝ) + 1) * R < min ρ r0)
    (hCbR : Cb * R ≤ c x0)
    (a : Space d) (hx0a : x0 ∈ openPrism i j a 1 (R / 512))
    (hfin : ∀ᶠ n in atTop, (Z n).Finite)
    (hbase : ∀ᶠ n in atTop, ∀ k : ℕ, (Z n).Finite →
      (∀ z ∈ Z n ∩ openPrism i j a 1 R, (k : ℝ) ≤ heightReal linfNorm (Z n) z) →
      ∀ y : Space d, (∀ l, |y l| ≤ R / 256) →
        (n : ℝ) ^ (-(1 / (d : ℝ))) * (k : ℝ) + Cb * R * (1 : ℝ) ^ (1 / (d : ℝ)) ≤
          rescaledHeight linfNorm n (Z n) (a + prismLinear i j 1 y)) :
    False := by
  set κ : ℝ := (d : ℝ) + 1 with hκdef
  have hκ : 0 < κ := by positivity
  -- the sup-ball of radius `2R` about `x0`, a compact set
  set K : Set (Space d) := {z : Space d | linfNorm (z - x0) ≤ 2 * R} with hKdef
  have hKnorm : ∀ z ∈ K, ‖z - x0‖ ≤ κ * (2 * R) := by
    intro z hz
    calc ‖z - x0‖ ≤ κ * linfNorm (z - x0) := miAux_norm_le_linfNorm (z - x0)
      _ ≤ κ * (2 * R) := mul_le_mul_of_nonneg_left hz hκ.le
  have hKsub : K ⊆ Metric.closedBall x0 (κ * (2 * R)) := by
    intro z hz
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact hKnorm z hz
  have hKclosed : IsClosed K :=
    isClosed_le (continuous_linfNorm_miAux.comp (continuous_id.sub continuous_const))
      continuous_const
  have hKcpt : IsCompact K :=
    IsCompact.of_isClosed_subset (isCompact_closedBall x0 (κ * (2 * R))) hKclosed hKsub
  -- the Taylor constant and the small radius
  set ε : ℝ := Cb / (6 * κ) with hεdef
  have hε : 0 < ε := by positivity
  have hεκ : ε * κ = Cb / 6 := by
    rw [hεdef]
    field_simp
  have hsm : κ * (2 * R) = 2 * κ * R := by ring
  have hsmall1 : κ * (2 * R) < ρ := by
    have := lt_of_lt_of_le hRsmall (min_le_left ρ r0)
    linarith
  have hsmall2 : κ * (2 * R) < r0 := by
    have := lt_of_lt_of_le hRsmall (min_le_right ρ r0)
    linarith
  -- the strict lower bound on `K`
  set c' : ℝ := c x0 - Cb * R / 2 with hc'def
  have hc'nonneg : 0 ≤ c' := by
    have := mul_pos hCb hR
    linarith
  have hK_lt : ∀ z ∈ K, (c' : EReal) <
      lowerHalfRelaxedLimit (fun n => rescaledHeight linfNorm n (Z n)) z := by
    intro z hz
    have hzn : ‖z - x0‖ ≤ κ * (2 * R) := hKnorm z hz
    have hzρ : dist z x0 < ρ := by
      rw [dist_eq_norm]
      linarith
    have hzr0 : z ∈ Metric.closedBall x0 r0 := by
      rw [Metric.mem_closedBall, dist_eq_norm]
      linarith
    have hT := hTaylor z hzρ
    have hψz : c x0 - Cb * R / 3 ≤ ψ z := by
      have h1 : |ψ z - ψ x0| ≤ ε * (κ * (2 * R)) := by
        calc |ψ z - ψ x0| ≤ ε * ‖z - x0‖ := hT
          _ ≤ ε * (κ * (2 * R)) := mul_le_mul_of_nonneg_left hzn hε.le
      have h2 : ε * (κ * (2 * R)) = Cb * R / 3 := by
        have h3 : ε * (κ * (2 * R)) = 2 * (ε * κ) * R := by ring
        rw [h3, hεκ]
        ring
      rw [h2] at h1
      have h4 := (abs_le.1 h1).1
      linarith
    have hcz : c' < c z := by
      have hτ := htouch z hzr0
      have := mul_pos hCb hR
      linarith
    rw [← hc z]
    exact EReal.coe_lt_coe_iff.2 hcz
  have hunif : ∀ᶠ n : ℕ in atTop, ∀ y ∈ K, c' < rescaledHeight linfNorm n (Z n) y :=
    eventually_forall_lt_of_lt_lowerHalfRelaxedLimit hKcpt hK_lt
  -- the prism of radius `R` lies in the sup-ball `K`
  have hprismK : ∀ z ∈ openPrism i j a 1 R, z ∈ K := by
    intro z hz
    have h1 := linfNorm_sub_le_of_mem_openPrism_one i j hji hR.le hz
    have h2 := linfNorm_sub_le_of_mem_openPrism_one i j hji (by linarith : (0 : ℝ) ≤ R / 512) hx0a
    have h3 := linfNorm_sub_le' (z - a) (x0 - a)
    have h4 : (z - a) - (x0 - a) = z - x0 := by abel
    rw [h4] at h3
    show linfNorm (z - x0) ≤ 2 * R
    linarith
  -- the baseline along all large `n`
  have hEn : ∀ᶠ n : ℕ in atTop, ∀ y : Space d, (∀ l, |y l| ≤ R / 256) →
      (n : ℝ) ^ (-(1 / (d : ℝ))) * ((⌊(n : ℝ) ^ (1 / (d : ℝ)) * c'⌋₊ : ℕ) : ℝ) +
        Cb * R * (1 : ℝ) ^ (1 / (d : ℝ)) ≤
        rescaledHeight linfNorm n (Z n) (a + prismLinear i j 1 y) := by
    filter_upwards [hbase, hunif, hfin, eventually_ge_atTop 1] with n hbn hun hfn hn1
    intro y hy
    have hsample : ∀ z ∈ Z n ∩ openPrism i j a 1 R,
        ((⌊(n : ℝ) ^ (1 / (d : ℝ)) * c'⌋₊ : ℕ) : ℝ) ≤ heightReal linfNorm (Z n) z := by
      intro z hz
      exact lowerZero_floor_le_heightReal hn1 hc'nonneg (hun z (hprismK z hz.2))
    exact hbn _ hfn hsample y hy
  -- the recovering sequence at `x0`
  have hm : lowerHalfRelaxedLimit (fun n => rescaledHeight linfNorm n (Z n)) x0 =
      ((c x0 : ℝ) : EReal) := (hc x0).symm
  obtain ⟨kseq, yseq, hkseq, hyseq, hlim⟩ := lowerHalfRelaxedLimit_exists_recovery hm
  have hopen : IsOpen (openPrism i j a 1 (R / 512)) :=
    isOpen_openPrism i j hji a 1 (R / 512) one_ne_zero
  have hyev : ∀ᶠ m in atTop, yseq m ∈ openPrism i j a 1 (R / 512) :=
    hyseq.eventually (hopen.mem_nhds hx0a)
  have hA : Tendsto (fun m => (kseq m : ℝ) ^ (-(1 / (d : ℝ))) *
      ((⌊(kseq m : ℝ) ^ (1 / (d : ℝ)) * c'⌋₊ : ℕ) : ℝ)) atTop (𝓝 c') :=
    (tendsto_rescaled_floor hd hc'nonneg).comp hkseq
  have hB : Tendsto (fun m => rescaledHeight linfNorm (kseq m) (Z (kseq m)) (yseq m))
      atTop (𝓝 (c x0)) := hlim
  have hineq : ∀ᶠ m in atTop,
      (kseq m : ℝ) ^ (-(1 / (d : ℝ))) * ((⌊(kseq m : ℝ) ^ (1 / (d : ℝ)) * c'⌋₊ : ℕ) : ℝ) +
        Cb * R * (1 : ℝ) ^ (1 / (d : ℝ)) ≤
        rescaledHeight linfNorm (kseq m) (Z (kseq m)) (yseq m) := by
    filter_upwards [hkseq.eventually hEn, hyev] with m hj hym
    simp only [openPrism, Set.mem_image, Set.mem_setOf_eq] at hym
    obtain ⟨w, hw, hwy⟩ := hym
    have hwR : ∀ l, |w l| ≤ R / 256 := fun l => by
      have := (hw l).le
      linarith
    have key := hj w hwR
    rw [hwy] at key
    exact key
  have hA' : Tendsto (fun m => (kseq m : ℝ) ^ (-(1 / (d : ℝ))) *
      ((⌊(kseq m : ℝ) ^ (1 / (d : ℝ)) * c'⌋₊ : ℕ) : ℝ) + Cb * R * (1 : ℝ) ^ (1 / (d : ℝ)))
      atTop (𝓝 (c' + Cb * R * (1 : ℝ) ^ (1 / (d : ℝ)))) :=
    hA.add_const _
  have hle : c' + Cb * R * (1 : ℝ) ^ (1 / (d : ℝ)) ≤ c x0 :=
    le_of_tendsto_of_tendsto hA' hB hineq
  rw [Real.one_rpow, mul_one] at hle
  have := mul_pos hCb hR
  linarith

end ParetoPeeling.HigherDim
