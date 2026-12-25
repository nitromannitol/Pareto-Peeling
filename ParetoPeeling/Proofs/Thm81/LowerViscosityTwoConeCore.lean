import ParetoPeeling.Proofs.Thm81.LowerViscosityTwoConeTaylor
import ParetoPeeling.Proofs.Thm81.LowerViscosityZeroCore
import ParetoPeeling.Proofs.Thm81.MovingIntervalAuxProofL4
import ParetoPeeling.Proofs.Thm81.MovingIntervalAuxProofL5
import ParetoPeeling.Steps.Thm81.LowerHalfRelaxed
import ParetoPeeling.Steps.Thm81.RelaxedRecovery
import ParetoPeeling.Steps.Thm81.OpenPrism

/-! # Thin-prism core of the two-active-cone case (B1)

Let `k ≠ j` and suppose the derivative of the test at `x0` is `c0 (v k - v j)`: the gradient points
along the thin direction of `prismLinear k j`. The second-order Taylor bound then gives
`ψ ≥ h - C₁ r²` on the thin prism of thickness `r²` and width `r` about `x0`, with
`C₁ = 2 |c0| + L (2 (d+1))²`. The dense prism baseline with `δ = R = r` gives growth
`Cb r · r^{1/d}` there, which beats `r²` for small `r`. Uniform recovery of the lower limit on the
prism and the recovering sequence at `x0` then give a contradiction. -/

open Set Filter Topology Metric

namespace ParetoPeeling.HigherDim

/-- Coordinates of the normalized prism map with thickness `δ ∈ [0, 1]` stay within `R`. -/
theorem prismLinear_abs_le_of_le_one {d : ℕ} (i j : Fin d) (hji : j ≠ i) {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) {w : Space d} {R : ℝ} (hw : ∀ k, |w k| ≤ R) (l : Fin d) :
    |(prismLinear i j δ w) l| ≤ R := by
  by_cases hli : l = i
  · rw [hli, prismLinear_first]
    have h1 := hw i
    have h2 := hw j
    have hδw : |δ * w i| ≤ R := by
      rw [abs_mul, abs_of_nonneg hδ0]
      nlinarith [abs_nonneg (w i)]
    rw [abs_le] at h1 h2 hδw ⊢
    constructor <;> linarith [hδw.1, hδw.2]
  by_cases hlj : l = j
  · rw [hlj, prismLinear_second i j hji]
    have h1 := hw i
    have h2 := hw j
    have hδw : |δ * w i| ≤ R := by
      rw [abs_mul, abs_of_nonneg hδ0]
      nlinarith [abs_nonneg (w i)]
    rw [abs_le] at h1 h2 hδw ⊢
    constructor <;> linarith [hδw.1, hδw.2]
  · rw [prismLinear_other i j l hli hlj]
    exact hw l

/-- **Thin-prism core.** Under the thin pattern `fderiv ψ x0 v = c0 (v k - v j)`, the second-order
Taylor bound, uniform recovery, the thin-prism baseline with `δ = R = r`, and the recovering sequence
at `x0`, there is no such test. -/
theorem twoCone_B1_core {d : ℕ} (hd : 1 ≤ d) (k j : Fin d) (hjk : j ≠ k)
    (Z : ℕ → Set (Space d)) (c : Space d → ℝ)
    (hc : ∀ y, (c y : EReal) = lowerHalfRelaxedLimit (fun n => rescaledHeight linfNorm n (Z n)) y)
    (x0 : Space d) (ψ : Space d → ℝ) (hψx : ψ x0 = c x0)
    (r0 : ℝ) (htouch : ∀ y ∈ Metric.closedBall x0 r0, ψ y ≤ c y)
    (L ρ : ℝ) (hL0 : 0 ≤ L)
    (hTaylor : ∀ v : Space d, ‖v‖ < ρ → |ψ (x0 + v) - ψ x0 - fderiv ℝ ψ x0 v| ≤ L * ‖v‖ ^ 2)
    (c0 : ℝ) (hthin : ∀ v : Space d, fderiv ℝ ψ x0 v = c0 * (v k - v j))
    (Cb : ℝ) (hCb : 0 < Cb)
    (r : ℝ) (hr : 0 < r) (hr1 : r ≤ 1)
    (hrT : 2 * ((d : ℝ) + 1) * r < ρ) (hrt : 2 * ((d : ℝ) + 1) * r < r0)
    (hsmallpos : (2 * |c0| + L * (2 * ((d : ℝ) + 1)) ^ 2) * r ^ 2 +
      Cb / 2 * r * r ^ (1 / (d : ℝ)) ≤ c x0)
    (hcontra : (2 * |c0| + L * (2 * ((d : ℝ) + 1)) ^ 2) * r ^ 2 <
      Cb / 2 * r * r ^ (1 / (d : ℝ)))
    (a : Space d) (hx0a : x0 ∈ openPrism k j a r (r / 512))
    (hfin : ∀ᶠ n in atTop, (Z n).Finite)
    (hbase : ∀ᶠ n in atTop, ∀ kk : ℕ, (Z n).Finite →
      (∀ z ∈ Z n ∩ openPrism k j a r r, (kk : ℝ) ≤ heightReal linfNorm (Z n) z) →
      ∀ y : Space d, (∀ l, |y l| ≤ r / 256) →
        (n : ℝ) ^ (-(1 / (d : ℝ))) * (kk : ℝ) + Cb * r * r ^ (1 / (d : ℝ)) ≤
          rescaledHeight linfNorm n (Z n) (a + prismLinear k j r y)) :
    False := by
  set κ : ℝ := (d : ℝ) + 1 with hκdef
  have hκ : 0 < κ := by positivity
  set C1 : ℝ := 2 * |c0| + L * (2 * κ) ^ 2 with hC1def
  set η : ℝ := Cb / 2 * r * r ^ (1 / (d : ℝ)) with hηdef
  have hrpow : 0 < r ^ (1 / (d : ℝ)) := Real.rpow_pos_of_pos hr _
  have hηpos : 0 < η := by positivity
  -- the compact thin prism region
  set f : Space d → Space d := fun w => a + prismLinear k j r w with hfdef
  have hfcont : Continuous f :=
    continuous_const.add (LinearMap.continuous_of_finiteDimensional _)
  set K' : Set (Space d) := f '' {w : Space d | linfNorm w ≤ r} with hK'def
  have hK'cpt : IsCompact K' := (isCompact_linfBall_miAux r).image hfcont
  -- the query point `x0 = f w0` with `|w0 l| < r / 512`
  obtain ⟨w0, hw0, hfw0⟩ : ∃ w0 : Space d, (∀ l, |w0 l| < r / 512) ∧
      a + prismLinear k j r w0 = x0 := by
    simpa [openPrism] using hx0a
  -- displacement of the thin prism from `x0`
  have hdisp : ∀ z ∈ K', ‖z - x0‖ ≤ κ * (2 * r) ∧
      |(z - x0) k - (z - x0) j| ≤ 2 * r ^ 2 := by
    rintro z ⟨w, hw, rfl⟩
    have hv : f w - x0 = prismLinear k j r (w - w0) := by
      show (a + prismLinear k j r w) - x0 = prismLinear k j r (w - w0)
      rw [← hfw0]
      simp only [map_sub]
      abel
    have hwl : ∀ l, |w l| ≤ r := fun l => (abs_coordinate_le_linfNorm w l).trans hw
    have hwdiff : ∀ l, |(w - w0) l| ≤ r + r / 512 := by
      intro l
      have h1 : |(w - w0) l| ≤ |w l| + |w0 l| := by
        simp only [PiLp.sub_apply]
        exact abs_sub _ _
      linarith [hwl l, (hw0 l).le]
    have hvnorm : linfNorm (f w - x0) ≤ r + r / 512 := by
      rw [hv]
      exact linfNorm_le_of_forall_abs_le (by positivity)
        (fun l => prismLinear_abs_le_of_le_one k j hjk hr.le hr1 hwdiff l)
    constructor
    · have h1 := miAux_norm_le_linfNorm (f w - x0)
      have h2 : κ * linfNorm (f w - x0) ≤ κ * (2 * r) :=
        mul_le_mul_of_nonneg_left (by linarith [hvnorm]) hκ.le
      linarith
    · rw [hv, prismLinear_first, prismLinear_second k j hjk]
      have he : (r * (w - w0) k + (w - w0) j) / 2 - ((w - w0) j - r * (w - w0) k) / 2 =
          r * (w - w0) k := by ring
      rw [he, abs_mul, abs_of_pos hr]
      have h1 : |(w - w0) k| ≤ r + r / 512 := hwdiff k
      nlinarith [abs_nonneg ((w - w0) k)]
  -- the thin prism lies in the touching ball and in the Taylor ball
  have hball_K' : ∀ z ∈ K', z ∈ Metric.closedBall x0 r0 ∧ ‖z - x0‖ < ρ := by
    intro z hz
    have hn := (hdisp z hz).1
    have hd : dist z x0 ≤ κ * (2 * r) := by
      rw [dist_eq_norm]
      exact hn
    constructor
    · exact mem_closedBall.2 (hd.trans (by linarith [hrt]))
    · rw [← dist_eq_norm]
      exact lt_of_le_of_lt hd (by linarith [hrT])
  -- the lower bound `ψ ≥ h - C₁ r²` on the thin prism
  have hlow : ∀ z ∈ K', c x0 - C1 * r ^ 2 ≤ ψ z := by
    intro z hz
    obtain ⟨hn, hthinb⟩ := hdisp z hz
    obtain ⟨_, hzρ⟩ := hball_K' z hz
    have hxv : x0 + (z - x0) = z := by abel
    have hT := hTaylor (z - x0) hzρ
    rw [hxv] at hT
    have hd := hthin (z - x0)
    have hcomb : |c0 * ((z - x0) k - (z - x0) j)| ≤ |c0| * (2 * r ^ 2) := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left hthinb (abs_nonneg _)
    have hLv : L * ‖z - x0‖ ^ 2 ≤ L * (2 * κ) ^ 2 * r ^ 2 := by
      have h1 : ‖z - x0‖ ^ 2 ≤ (κ * (2 * r)) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hn 2
      have h2 : L * ‖z - x0‖ ^ 2 ≤ L * (κ * (2 * r)) ^ 2 :=
        mul_le_mul_of_nonneg_left h1 hL0
      calc L * ‖z - x0‖ ^ 2 ≤ L * (κ * (2 * r)) ^ 2 := h2
        _ = L * (2 * κ) ^ 2 * r ^ 2 := by ring
    have h1 := (abs_le.1 hT).1
    have h2 := (abs_le.1 hcomb).1
    rw [hd] at h1
    rw [hψx] at h1
    have hC1 : C1 * r ^ 2 = 2 * |c0| * r ^ 2 + L * (2 * κ) ^ 2 * r ^ 2 := by
      rw [hC1def]
      ring
    linarith
  -- the constant `c'` of the uniform recovery
  set c' : ℝ := c x0 - C1 * r ^ 2 - η with hc'def
  have hc'nonneg : 0 ≤ c' := by
    rw [hc'def]
    linarith [hsmallpos]
  have hK'lt : ∀ z ∈ K', (c' : EReal) <
      lowerHalfRelaxedLimit (fun n => rescaledHeight linfNorm n (Z n)) z := by
    intro z hz
    have hzψ := hlow z hz
    have hzc := htouch z (hball_K' z hz).1
    have hlt : c' < c z := by
      rw [hc'def]
      linarith
    rw [← hc z]
    exact EReal.coe_lt_coe_iff.2 hlt
  have hunif : ∀ᶠ n : ℕ in atTop, ∀ y ∈ K', c' < rescaledHeight linfNorm n (Z n) y :=
    eventually_forall_lt_of_lt_lowerHalfRelaxedLimit hK'cpt hK'lt
  -- the open thin prism lies in `K'`
  have hprismK' : ∀ z ∈ openPrism k j a r r, z ∈ K' := by
    intro z hz
    simp only [openPrism, Set.mem_image, Set.mem_setOf_eq] at hz
    obtain ⟨w, hw, rfl⟩ := hz
    refine ⟨w, ?_, rfl⟩
    show linfNorm w ≤ r
    exact linfNorm_le_of_forall_abs_le hr.le (fun l => (hw l).le)
  -- the baseline along all large `n`
  have hEn : ∀ᶠ n : ℕ in atTop, ∀ y : Space d, (∀ l, |y l| ≤ r / 256) →
      (n : ℝ) ^ (-(1 / (d : ℝ))) * ((⌊(n : ℝ) ^ (1 / (d : ℝ)) * c'⌋₊ : ℕ) : ℝ) +
        Cb * r * r ^ (1 / (d : ℝ)) ≤
        rescaledHeight linfNorm n (Z n) (a + prismLinear k j r y) := by
    filter_upwards [hbase, hunif, hfin, eventually_ge_atTop 1] with n hbn hun hfn hn1
    intro y hy
    have hsample : ∀ z ∈ Z n ∩ openPrism k j a r r,
        ((⌊(n : ℝ) ^ (1 / (d : ℝ)) * c'⌋₊ : ℕ) : ℝ) ≤ heightReal linfNorm (Z n) z := by
      intro z hz
      exact lowerZero_floor_le_heightReal hn1 hc'nonneg (hun z (hprismK' z hz.2))
    exact hbn _ hfn hsample y hy
  -- the recovering sequence at `x0`
  have hm : lowerHalfRelaxedLimit (fun n => rescaledHeight linfNorm n (Z n)) x0 =
      ((c x0 : ℝ) : EReal) := (hc x0).symm
  obtain ⟨kseq, yseq, hkseq, hyseq, hlim⟩ := lowerHalfRelaxedLimit_exists_recovery hm
  have hopen : IsOpen (openPrism k j a r (r / 512)) :=
    isOpen_openPrism k j hjk a r (r / 512) hr.ne'
  have hyev : ∀ᶠ m in atTop, yseq m ∈ openPrism k j a r (r / 512) :=
    hyseq.eventually (hopen.mem_nhds hx0a)
  have hA : Tendsto (fun m => (kseq m : ℝ) ^ (-(1 / (d : ℝ))) *
      ((⌊(kseq m : ℝ) ^ (1 / (d : ℝ)) * c'⌋₊ : ℕ) : ℝ)) atTop (𝓝 c') :=
    (tendsto_rescaled_floor hd hc'nonneg).comp hkseq
  have hB : Tendsto (fun m => rescaledHeight linfNorm (kseq m) (Z (kseq m)) (yseq m))
      atTop (𝓝 (c x0)) := hlim
  have hineq : ∀ᶠ m in atTop,
      (kseq m : ℝ) ^ (-(1 / (d : ℝ))) * ((⌊(kseq m : ℝ) ^ (1 / (d : ℝ)) * c'⌋₊ : ℕ) : ℝ) +
        Cb * r * r ^ (1 / (d : ℝ)) ≤
        rescaledHeight linfNorm (kseq m) (Z (kseq m)) (yseq m) := by
    filter_upwards [hkseq.eventually hEn, hyev] with m hj hym
    simp only [openPrism, Set.mem_image, Set.mem_setOf_eq] at hym
    obtain ⟨w, hw, hwy⟩ := hym
    have hwR : ∀ l, |w l| ≤ r / 256 := fun l => by
      have := (hw l).le
      linarith
    have key := hj w hwR
    rw [hwy] at key
    exact key
  have hA' : Tendsto (fun m => (kseq m : ℝ) ^ (-(1 / (d : ℝ))) *
      ((⌊(kseq m : ℝ) ^ (1 / (d : ℝ)) * c'⌋₊ : ℕ) : ℝ) + Cb * r * r ^ (1 / (d : ℝ)))
      atTop (𝓝 (c' + Cb * r * r ^ (1 / (d : ℝ)))) :=
    hA.add_const _
  have hle : c' + Cb * r * r ^ (1 / (d : ℝ)) ≤ c x0 :=
    le_of_tendsto_of_tendsto hA' hB hineq
  linarith [hle, hcontra, hc'def, hηdef]

end ParetoPeeling.HigherDim
