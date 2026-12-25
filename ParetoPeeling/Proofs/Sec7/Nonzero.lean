import ParetoPeeling.Steps.Sec7.Lemma73
import ParetoPeeling.Proofs.Sec7.BoxGrowth
import ParetoPeeling.Proofs.Sec4.LInfEstimate
import ParetoPeeling.Proofs.Sec2.AffineInvariance
import ParetoPeeling.Proofs.Sec6.ConeReduction
import ParetoPeeling.Proofs.Sec2.Durier

/-! # Lemma 7.3 (`lemma:degenerate-directions-nonzero`): proofs of the steps

Proofs of the steps of `ParetoPeeling.Steps.Sec7.Lemma73`:
* `lemma74Monotone_of_steps`: Lemma 7.4 with the monotone `ρ(t) = 1/(8 √(24/t))` of its proof, from the
  steps of `ParetoPeeling.Steps.Sec7.Lemma74` (the argument of `lemma74_of_steps`, which keeps `ρ` explicit);
* `lemma73QuadrantStep_of_lemma74Monotone`: the core argument, see below;
* `lemma73NormalFormStep_holds`: `T = L_{Q_p}` (eq. `eq:q-linear-map`) sends `w_p, v_p` to `e₁, e₂`,
  and `p' = (⟨p, w_p⟩, ⟨p, v_p⟩)` is a corner of `φ ∘ T^{-1}` with `Q_{p'} = [0, ∞)²`;
* `lemma73IntensityStep_holds`: change of variables for the intensity;
* `lemma73 : Lemma73NonzeroStmt`.

**The core argument** (`Q_p = [0, ∞)²`, so `𝒬_p = (-∞, 0] × [0, ∞)`;
the printed proof has the other orientation). Suppose `Dψ(x₀) = 0` and let
`t = ψ(x₀) = u_*(x₀)`, `ρ₀ = ρ(f(x₀)/2)`. A first-order expansion gives `ψ(y) ≥ t - (ρ₀/40)|y - x₀|` near `x₀`
(the printed second-order bound `t - cε²` is not needed). Take `ε ∈ ℚ` small and rational
`a ∈ ℚ²` with `|a - x₀|_∞ < ε`, and the four rational centres `q = a + 3ε(±1, ±1)`. Lemma 7.4 at `q` with
half-side `ε` and the corner points `y = q ± (2ε, ±2ε)` (all within `12ε` of `x₀`, so that eventually
`u_n(y) > (t - 13ρ₀ε/40) √n` by the touching) gives `u_n(q) ≥ (t - 13ρ₀ε/40 + ρ(f(q)) ε) √n`, and
`ρ(f(q)) ≥ ρ₀` by monotonicity (gap G-ρ). For `|z - x₀| < ε` the four centres lie in `z ± int(Q_p)`,
`z ± int(𝒬_p)`, so the height-value form of Lemma 6.2 (`Lemma74ConeMonotoneStep`) gives
`u_n(z) ≥ (t + ρ₀ε/2) √n` for all such `z` and all large `n` (the passage from rational centres to a ball).
Hence `u_*(x₀) ≥ t + ρ₀ε/2 > t`, a contradiction.
-/

open MeasureTheory ProbabilityTheory Filter Set
open scoped InnerProductSpace Pointwise ENNReal

universe u

namespace ParetoPeeling

/-! ## Lemma 7.4 with a monotone `ρ` -/

/-- **Lemma 7.4 with a monotone `ρ`**, from the steps of Lemma 7.4 (the argument of `lemma74_of_steps`, with
`ρ(t) = 1/(8 √(24/t))`). -/
theorem lemma74Monotone_of_steps (hmono : Lemma74ConeMonotoneStep) (hpeel : Lemma74ConePeelStep)
    (hcount : Lemma74CellCountStep.{u}) : Lemma74MonotoneStmt.{u} := by
  intro φ p hp hQ
  refine ⟨fun t => 1 / (8 * boxGrowthScale t), fun t ht => ?_, ?_, ?_⟩
  · have : 0 < boxGrowthScale t := Real.sqrt_pos.2 (by positivity)
    positivity
  · intro s hs t ht hst
    simp only [Set.mem_Ioi] at hs ht
    have h1 : 0 < boxGrowthScale t := Real.sqrt_pos.2 (by positivity)
    have h2 : boxGrowthScale t ≤ boxGrowthScale s :=
      Real.sqrt_le_sqrt (div_le_div_of_nonneg_left (by norm_num) hs hst)
    show 1 / (8 * boxGrowthScale s) ≤ 1 / (8 * boxGrowthScale t)
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  intro U f hU hUb hf Ω _ P _ X hX
  have hfin : ∀ᵐ ω ∂P, ∀ n, (X n ω).Finite := by
    refine ae_all_iff.2 fun n => ?_
    have := (hX n).ae_finite_inter MeasurableSet.univ (hf.poissonIntensity_lt_top hUb n _)
    simpa using this
  filter_upwards [hfin, hcount U f hU hUb hf Ω P X hX] with ω hfinω hcω
  intro x₀ hx₀ a ha hbox yPP yPM yMP yMM hPP hPM hMP hMM
  have hx₀box : x₀ ∈ x₀ +ᵥ rect (pt (-a) (-a)) (pt a a) := by
    refine ⟨0, ?_, by simp⟩
    have : (0 : ℝ) ≤ a := by exact_mod_cast ha.le
    simp only [rect, Set.mem_setOf_eq, PiLp.zero_apply, pt_zero, pt_one]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
  have hfx₀ : 0 < f x₀ := by have := (hbox hx₀box).2; linarith
  set L := boxGrowthScale (f x₀) with hLdef
  have hL : 0 < L := Real.sqrt_pos.2 (by positivity)
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have hlarge : ∀ᶠ n : ℕ in atTop, 4 ≤ (a : ℝ) / L * Real.sqrt n :=
    ((Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop
      (by positivity)).eventually_ge_atTop 4
  filter_upwards [hcω x₀ hx₀ a ha hbox, hlarge] with n hn hq
  set A := X n ω with hAdef
  have hA : A.Finite := hfinω n
  set h := boxGrowthSide (f x₀) n with hhdef
  set m := boxGrowthDepth a (f x₀) n with hmdef
  have hsqrt : 0 < Real.sqrt n := by
    rcases (Real.sqrt_nonneg (n : ℝ)).lt_or_eq with h' | h'
    · exact h'
    · rw [← h', mul_zero] at hq; norm_num at hq
  have hh : 0 < h := div_pos hL hsqrt
  have hah : (a : ℝ) / h = (a / L) * Real.sqrt n := by
    rw [hhdef, boxGrowthSide, ← hLdef]
    field_simp
  have hfl1 : 1 ≤ ⌊(a : ℝ) / h⌋₊ := Nat.le_floor (by rw [hah]; push_cast; linarith)
  have hmcast : (m : ℝ) + 1 = ⌊(a : ℝ) / h⌋₊ := by
    rw [hmdef, boxGrowthDepth, ← hhdef, Nat.cast_sub hfl1, Nat.cast_one, sub_add_cancel]
  have hm1 : ((m : ℝ) + 1) * h ≤ a := by
    rw [hmcast]
    calc (⌊(a : ℝ) / h⌋₊ : ℝ) * h ≤ (a / h) * h :=
          mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity)) hh.le
      _ = a := div_mul_cancel₀ _ hh.ne'
  have hm2 : (a / L) * Real.sqrt n - 2 ≤ m := by
    have := Nat.lt_floor_add_one ((a : ℝ) / h)
    rw [← hmcast, hah] at this
    linarith
  set K := min (min (height φ A yPP) (height φ A yMM)) (min (height φ A yMP) (height φ A yPM)) with hK
  have hbase : ∀ z : Plane, (∀ i, |z i - x₀ i| < ((m : ℝ) + 1) * h) → K ≤ height φ A z := by
    intro z hz
    have hz0 := abs_lt.1 ((hz 0).trans_le hm1)
    have hz1 := abs_lt.1 ((hz 1).trans_le hm1)
    obtain ⟨hPP0, hPP1⟩ := PlanarNorm.le_of_mem_vadd_interior_flatCone hQ hPP
    obtain ⟨hMM0, hMM1⟩ := PlanarNorm.le_of_mem_vadd_neg_interior_flatCone hQ hMM
    obtain ⟨hMP0, hMP1⟩ := PlanarNorm.le_of_mem_vadd_interior_facetCone hp hQ hMP
    obtain ⟨hPM0, hPM1⟩ := PlanarNorm.le_of_mem_vadd_neg_interior_facetCone hp hQ hPM
    simp only [PiLp.add_apply, pt_zero, pt_one] at hPP0 hPP1 hMM0 hMM1 hMP0 hMP1 hPM0 hPM1
    exact hmono φ A hA p hp z yPP yMM yMP yPM
      (PlanarNorm.mem_vadd_interior_flatCone_of_lt hQ (by linarith) (by linarith))
      (PlanarNorm.mem_vadd_neg_interior_flatCone_of_lt hQ (by linarith) (by linarith))
      (PlanarNorm.mem_vadd_interior_facetCone_of_lt hp hQ (by linarith) (by linarith))
      (PlanarNorm.mem_vadd_neg_interior_facetCone_of_lt hp hQ (by linarith) (by linarith))
  have hchain := boxGrowth_chain hpeel hA hp hQ hh m K hbase
  set G := (boxGrowthGoodLevels A x₀ h m).card with hGdef
  have hG : (a / L) * Real.sqrt n / 8 ≤ G := by linarith
  rw [hK, ← natCast_toNat_height hA yPP, ← natCast_toNat_height hA yMM, ← natCast_toNat_height hA yMP,
    ← natCast_toNat_height hA yPM, ← natCast_toNat_height hA x₀] at hchain
  have hcm : ∀ a b : ℕ, ((min a b : ℕ) : ℕ∞) = min (a : ℕ∞) b := fun a b => Nat.mono_cast.map_min
  rw [← hcm, ← hcm, ← hcm, ← Nat.cast_add] at hchain
  have hnat : min (min (height φ A yPP).toNat (height φ A yMM).toNat)
      (min (height φ A yMP).toNat (height φ A yPM).toNat) + G ≤ (height φ A x₀).toNat := by
    exact_mod_cast hchain
  have hreal : (min (min (heightReal φ A yPP) (heightReal φ A yMM))
      (min (heightReal φ A yMP) (heightReal φ A yPM))) + G ≤ heightReal φ A x₀ := by
    simp only [heightReal]
    exact_mod_cast hnat
  have hmin : min (min (heightReal φ A yPP) (heightReal φ A yPM))
      (min (heightReal φ A yMP) (heightReal φ A yMM)) ≤
      min (min (heightReal φ A yPP) (heightReal φ A yMM))
        (min (heightReal φ A yMP) (heightReal φ A yPM)) := by
    refine le_min (le_min ?_ ?_) (le_min ?_ ?_) <;> simp
  have hρ : 1 / (8 * L) * (a : ℝ) * Real.sqrt n = (a / L) * Real.sqrt n / 8 := by
    field_simp
  show _ + 1 / (8 * boxGrowthScale (f x₀)) * (a : ℝ) * Real.sqrt n ≤ _
  rw [← hLdef, hρ]
  linarith

/-! ## Auxiliary facts -/

/-- `|x_i| ≤ |x|`. -/
lemma abs_coord_le_norm (x : Plane) (i : Fin 2) : |x i| ≤ ‖x‖ := by
  have := PiLp.norm_apply_le x i
  rwa [Real.norm_eq_abs] at this

/-- `|x| ≤ |x₁| + |x₂|`. -/
lemma norm_le_abs_coord_add_abs_coord (x : Plane) : ‖x‖ ≤ |x 0| + |x 1| := by
  have h := norm_sq_eq_coord x
  have h0 := abs_nonneg (x 0)
  have h1 := abs_nonneg (x 1)
  have e0 : x 0 * x 0 = |x 0| * |x 0| := (abs_mul_abs_self _).symm
  have e1 : x 1 * x 1 = |x 1| * |x 1| := (abs_mul_abs_self _).symm
  have := abs_le_iff_mul_self_le.2 (show ‖x‖ * ‖x‖ ≤ (|x 0| + |x 1|) * (|x 0| + |x 1|) by
    nlinarith [mul_nonneg h0 h1])
  rwa [abs_norm, abs_of_nonneg (add_nonneg h0 h1)] at this

/-- `ū_n = n^{-1/2} u_n` as a quotient by `√n`. -/
lemma rescaledHeight_eq_div_sqrt (φ : PlanarNorm) (n : ℕ) (A : Set Plane) (y : Plane) :
    rescaledHeight φ n A y = heightReal φ A y / Real.sqrt n := by
  rw [rescaledHeight, Real.sqrt_eq_rpow, Real.rpow_neg (Nat.cast_nonneg n), inv_mul_eq_div]

/-- If `c < u_*(x)` then `c < u_n(x)` for all large `n` (eq. `eq:lower-half-relaxed`). -/
lemma eventually_lt_of_lt_lowerHalfRelaxedLimit {u : ℕ → Plane → ℝ} {x : Plane} {c : ℝ}
    (h : (c : EReal) < lowerHalfRelaxedLimit u x) : ∀ᶠ n : ℕ in atTop, c < u n x := by
  obtain ⟨δ, hδ, hlt⟩ := exists_lt_relaxedInf h
  filter_upwards [eventually_one_le_and_inv_le hδ] with n ⟨hn, hinv⟩
  have := hlt.trans_le (relaxedInf_le_coe (y := x) hn (by simpa using hinv))
  exact EReal.coe_lt_coe_iff.1 this

/-- If `u_n ≥ c` on `B(x, δ)` for all large `n`, then `u_*(x) ≥ c` (eq. `eq:lower-half-relaxed`). -/
lemma le_lowerHalfRelaxedLimit_of_eventually {u : ℕ → Plane → ℝ} {x : Plane} {c δ : ℝ} (hδ : 0 < δ)
    (h : ∀ᶠ n : ℕ in atTop, ∀ z, ‖z - x‖ < δ → c ≤ u n z) : (c : EReal) ≤ lowerHalfRelaxedLimit u x := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 h
  have hδ' : 0 < min (δ / 2) (((N : ℝ) + 1)⁻¹) := lt_min (by linarith) (by positivity)
  refine le_trans ?_ (relaxedInf_le_lowerHalfRelaxedLimit hδ')
  refine le_iInf₂ fun n hn => le_iInf₂ fun y hy => ?_
  have hn' : 0 ≤ (n : ℝ)⁻¹ := by positivity
  have hm1 := min_le_left (δ / 2) (((N : ℝ) + 1)⁻¹)
  have hm2 := min_le_right (δ / 2) (((N : ℝ) + 1)⁻¹)
  have h1 : (n : ℝ)⁻¹ ≤ ((N : ℝ) + 1)⁻¹ := by linarith [norm_nonneg (y - x)]
  have h2 : ‖y - x‖ < δ := by linarith
  have hNn : N ≤ n := by have := succ_le_of_inv_le hn h1; omega
  exact EReal.coe_le_coe_iff.2 (hN n hNn y h2)

/-- If four points of heights `≥ c` (as reals) have their minimal height `≤ u_A(x)`, then `u_A(x) ≥ c`. -/
lemma le_heightReal_of_min_height_le {φ : PlanarNorm} {A : Set Plane} (hA : A.Finite) {x y₁ y₂ y₃ y₄ : Plane}
    {c : ℝ} (hmin : min (min (height φ A y₁) (height φ A y₂)) (min (height φ A y₃) (height φ A y₄)) ≤
      height φ A x)
    (h₁ : c ≤ heightReal φ A y₁) (h₂ : c ≤ heightReal φ A y₂) (h₃ : c ≤ heightReal φ A y₃)
    (h₄ : c ≤ heightReal φ A y₄) : c ≤ heightReal φ A x := by
  have key : ∀ y, height φ A y ≤ height φ A x → c ≤ heightReal φ A y → c ≤ heightReal φ A x :=
    fun y hy hc => hc.trans (by
      unfold heightReal
      exact_mod_cast ENat.toNat_le_toNat hy (height_ne_top hA x))
  rcases min_choice (min (height φ A y₁) (height φ A y₂)) (min (height φ A y₃) (height φ A y₄)) with e | e <;>
    rw [e] at hmin
  · rcases min_choice (height φ A y₁) (height φ A y₂) with e' | e' <;> rw [e'] at hmin
    · exact key _ hmin h₁
    · exact key _ hmin h₂
  · rcases min_choice (height φ A y₃) (height φ A y₄) with e' | e' <;> rw [e'] at hmin
    · exact key _ hmin h₃
    · exact key _ hmin h₄

/-! ## The core argument (`Q_p = [0, ∞)²`) -/

/-- **`Lemma73QuadrantStep`**, from Lemma 7.4 with a monotone
`ρ` and the height-value form of Lemma 6.2 (`Lemma74ConeMonotoneStep`); see the module docstring. -/
theorem lemma73QuadrantStep_of_lemma74Monotone (h74 : Lemma74MonotoneStmt.{u})
    (hmono : Lemma74ConeMonotoneStep) : Lemma73QuadrantStep.{u} := by
  intro φ p hp hQ U f hU hUb hf Ω _ P _ X hX
  obtain ⟨ρ, hρpos, hρmono, h74'⟩ := h74 φ p hp hQ
  have hfin : ∀ᵐ ω ∂P, ∀ n, (X n ω).Finite := by
    refine ae_all_iff.2 fun n => ?_
    have := (hX n).ae_finite_inter MeasurableSet.univ (hf.poissonIntensity_lt_top hUb n _)
    simpa using this
  filter_upwards [hfin, h74' U f hU hUb hf Ω P X hX] with ω hfinω hbox
  intro x₀ hx₀ ψ hψ htouch hgrad
  obtain ⟨r₀, hr₀, hle, heq⟩ := htouch
  have hs₀ : 0 < f x₀ := hf.2.1 x₀ hx₀
  have hρ₀ : 0 < ρ (f x₀ / 2) := hρpos _ (half_pos hs₀)
  set ρ₀ := ρ (f x₀ / 2) with hρ₀def
  have hη : 0 < ρ₀ / 40 := div_pos hρ₀ (by norm_num)
  set t := ψ x₀ with htdef
  -- first-order expansion at a critical point
  have hfd : fderiv ℝ ψ x₀ = 0 := by simpa [gradient] using hgrad
  have hd := hψ.differentiableAt.hasFDerivAt
  rw [hfd] at hd
  obtain ⟨r₁, hr₁, htay⟩ : ∃ r₁ > 0, ∀ y, ‖y - x₀‖ < r₁ → t - ρ₀ / 40 * ‖y - x₀‖ ≤ ψ y := by
    have := (hasFDerivAt_iff_isLittleO.1 hd).def hη
    obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 this
    refine ⟨r, hr, fun y hy => ?_⟩
    have h1 : |ψ y - ψ x₀| ≤ ρ₀ / 40 * ‖y - x₀‖ := by
      simpa using hball (show dist y x₀ < r by rwa [dist_eq_norm])
    have := neg_abs_le (ψ y - ψ x₀)
    linarith
  -- `U` is open and `f` is continuous at `x₀`
  obtain ⟨r₂, hr₂, hfU⟩ : ∃ r₂ > 0, ∀ y, ‖y - x₀‖ < r₂ →
      y ∈ U ∧ 3 * f x₀ / 4 < f y ∧ f y < 5 * f x₀ / 4 := by
    obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.1 hU x₀ hx₀
    have hcont : ContinuousAt f x₀ := hf.2.2.continuousAt (hU.mem_nhds hx₀)
    obtain ⟨r', hr', hf'⟩ := Metric.continuousAt_iff.1 hcont (f x₀ / 4) (div_pos hs₀ (by norm_num))
    refine ⟨min r r', lt_min hr hr', fun y hy => ⟨hrU ?_, ?_⟩⟩
    · rw [Metric.mem_ball, dist_eq_norm]
      exact hy.trans_le (min_le_left _ _)
    · have := hf' (show dist y x₀ < r' by rw [dist_eq_norm]; exact hy.trans_le (min_le_right _ _))
      rw [Real.dist_eq, abs_lt] at this
      constructor <;> linarith
  -- the scale `ε ∈ ℚ`
  have hR : 0 < min r₀ (min r₁ r₂) / 13 := div_pos (lt_min hr₀ (lt_min hr₁ hr₂)) (by norm_num)
  obtain ⟨ε, hε0, hεR⟩ := exists_rat_btwn hR
  have hε : (0 : ℚ) < ε := by exact_mod_cast hε0
  have hm0 := min_le_left r₀ (min r₁ r₂)
  have hm1 := min_le_right r₀ (min r₁ r₂)
  have hm2 := min_le_left r₁ r₂
  have hm3 := min_le_right r₁ r₂
  -- rational approximations of `x₀`
  obtain ⟨a₁, ha₁l, ha₁r⟩ := exists_rat_btwn (show x₀ 0 - ε < x₀ 0 + ε by linarith)
  obtain ⟨a₂, ha₂l, ha₂r⟩ := exists_rat_btwn (show x₀ 1 - ε < x₀ 1 + ε by linarith)
  have hρε : 0 < ρ₀ * ε := mul_pos hρ₀ hε0
  -- lower bound at points near `x₀`, from the touching
  have hnear : ∀ y : Plane, |y 0 - x₀ 0| ≤ 6 * ε → |y 1 - x₀ 1| ≤ 6 * ε →
      ∀ᶠ n : ℕ in atTop, (t - 13 * (ρ₀ / 40) * ε) * Real.sqrt n < heightReal φ (X n ω) y := by
    intro y hy0 hy1
    have hy : ‖y - x₀‖ ≤ 12 * ε := by
      have := norm_le_abs_coord_add_abs_coord (y - x₀)
      simp only [PiLp.sub_apply] at this
      linarith
    have hψy := htay y (by linarith)
    have hyr : y ∈ Metric.closedBall x₀ r₀ := by
      rw [Metric.mem_closedBall, dist_eq_norm]
      linarith
    have hlt : ((t - 13 * (ρ₀ / 40) * ε : ℝ) : EReal) <
        lowerHalfRelaxedLimit (fun n => rescaledHeight φ n (X n ω)) y := by
      refine lt_of_lt_of_le (EReal.coe_lt_coe_iff.2 ?_) (hle y hyr)
      have : ρ₀ / 40 * ‖y - x₀‖ ≤ ρ₀ / 40 * (12 * ε) := mul_le_mul_of_nonneg_left hy hη.le
      linarith
    filter_upwards [eventually_lt_of_lt_lowerHalfRelaxedLimit hlt, eventually_ge_atTop 1] with n hn hn1
    have hn' : t - 13 * (ρ₀ / 40) * ε < rescaledHeight φ n (X n ω) y := hn
    have hsq : 0 < Real.sqrt n := Real.sqrt_pos.2 (by exact_mod_cast hn1)
    rw [rescaledHeight_eq_div_sqrt, lt_div_iff₀ hsq] at hn'
    exact hn'
  -- the gain of Lemma 7.4 at a rational centre `q` near `x₀`
  have hgain : ∀ q ∈ rationalPoints, |q 0 - x₀ 0| ≤ 4 * ε → |q 1 - x₀ 1| ≤ 4 * ε →
      ∀ᶠ n : ℕ in atTop, (t - 13 * (ρ₀ / 40) * ε + ρ₀ * ε) * Real.sqrt n ≤ heightReal φ (X n ω) q := by
    intro q hq hq0 hq1
    obtain ⟨hq0l, hq0r⟩ := abs_le.1 hq0
    obtain ⟨hq1l, hq1r⟩ := abs_le.1 hq1
    have hqf := hfU q (by
      have := norm_le_abs_coord_add_abs_coord (q - x₀)
      simp only [PiLp.sub_apply] at this
      linarith)
    have hboxq : q +ᵥ rect (pt (-ε) (-ε)) (pt ε ε) ⊆ {x | x ∈ U ∧ f q / 2 < f x} := by
      rintro _ ⟨z, hz, rfl⟩
      simp only [rect, Set.mem_setOf_eq, pt_zero, pt_one] at hz
      obtain ⟨hz1, hz2, hz3, hz4⟩ := hz
      have hw := hfU (q +ᵥ z) (by
        rw [vadd_eq_add]
        have := norm_le_abs_coord_add_abs_coord (q + z - x₀)
        simp only [PiLp.sub_apply, PiLp.add_apply] at this
        have e0 : |q 0 + z 0 - x₀ 0| ≤ 5 * ε := abs_le.2 ⟨by push_cast at *; linarith,
          by push_cast at *; linarith⟩
        have e1 : |q 1 + z 1 - x₀ 1| ≤ 5 * ε := abs_le.2 ⟨by push_cast at *; linarith,
          by push_cast at *; linarith⟩
        linarith)
      refine ⟨hw.1, ?_⟩
      linarith [hw.2.1, hqf.2.2]
    have hPP : q + pt (2 * ε) (2 * ε) ∈ (q + pt ε ε) +ᵥ interior (φ.flatCone p) :=
      PlanarNorm.mem_vadd_interior_flatCone_of_lt hQ (by simp; linarith) (by simp; linarith)
    have hPM : q + pt (2 * ε) (-(2 * ε)) ∈ (q + pt ε (-ε)) +ᵥ -interior (φ.facetCone p) :=
      PlanarNorm.mem_vadd_neg_interior_facetCone_of_lt hp hQ (by simp; linarith) (by simp; linarith)
    have hMP : q + pt (-(2 * ε)) (2 * ε) ∈ (q + pt (-ε) ε) +ᵥ interior (φ.facetCone p) :=
      PlanarNorm.mem_vadd_interior_facetCone_of_lt hp hQ (by simp; linarith) (by simp; linarith)
    have hMM : q + pt (-(2 * ε)) (-(2 * ε)) ∈ (q + pt (-ε) (-ε)) +ᵥ -interior (φ.flatCone p) :=
      PlanarNorm.mem_vadd_neg_interior_flatCone_of_lt hQ (by simp; linarith) (by simp; linarith)
    have hb := hbox q hq ε hε (by exact_mod_cast hboxq) _ _ _ _ (by exact_mod_cast hPP)
      (by exact_mod_cast hPM) (by exact_mod_cast hMP) (by exact_mod_cast hMM)
    have nPP := hnear (q + pt (2 * ε) (2 * ε))
      (abs_le.2 ⟨by simp; linarith, by simp; linarith⟩) (abs_le.2 ⟨by simp; linarith, by simp; linarith⟩)
    have nPM := hnear (q + pt (2 * ε) (-(2 * ε)))
      (abs_le.2 ⟨by simp; linarith, by simp; linarith⟩) (abs_le.2 ⟨by simp; linarith, by simp; linarith⟩)
    have nMP := hnear (q + pt (-(2 * ε)) (2 * ε))
      (abs_le.2 ⟨by simp; linarith, by simp; linarith⟩) (abs_le.2 ⟨by simp; linarith, by simp; linarith⟩)
    have nMM := hnear (q + pt (-(2 * ε)) (-(2 * ε)))
      (abs_le.2 ⟨by simp; linarith, by simp; linarith⟩) (abs_le.2 ⟨by simp; linarith, by simp; linarith⟩)
    filter_upwards [hb, nPP, nPM, nMP, nMM] with n hbn h1 h2 h3 h4
    have hsq : 0 ≤ Real.sqrt n := Real.sqrt_nonneg _
    have hfq : 0 < f q := by linarith [hqf.2.1]
    have hρq : ρ₀ ≤ ρ (f q) := hρmono (half_pos hs₀) hfq (by linarith [hqf.2.1])
    have hmin := le_min (le_min h1.le h2.le) (le_min h3.le h4.le)
    have hgain' : ρ₀ * ε * Real.sqrt n ≤ ρ (f q) * ε * Real.sqrt n :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hρq hε0.le) hsq
    push_cast at hbn
    linarith
  -- the four rational centres
  have hQ1 := hgain (pt ((a₁ + 3 * ε : ℚ) : ℝ) ((a₂ + 3 * ε : ℚ) : ℝ)) ⟨_, _, rfl⟩
    (abs_le.2 ⟨by simp; linarith, by simp; linarith⟩) (abs_le.2 ⟨by simp; linarith, by simp; linarith⟩)
  have hQ2 := hgain (pt ((a₁ - 3 * ε : ℚ) : ℝ) ((a₂ - 3 * ε : ℚ) : ℝ)) ⟨_, _, rfl⟩
    (abs_le.2 ⟨by simp; linarith, by simp; linarith⟩) (abs_le.2 ⟨by simp; linarith, by simp; linarith⟩)
  have hQ3 := hgain (pt ((a₁ - 3 * ε : ℚ) : ℝ) ((a₂ + 3 * ε : ℚ) : ℝ)) ⟨_, _, rfl⟩
    (abs_le.2 ⟨by simp; linarith, by simp; linarith⟩) (abs_le.2 ⟨by simp; linarith, by simp; linarith⟩)
  have hQ4 := hgain (pt ((a₁ + 3 * ε : ℚ) : ℝ) ((a₂ - 3 * ε : ℚ) : ℝ)) ⟨_, _, rfl⟩
    (abs_le.2 ⟨by simp; linarith, by simp; linarith⟩) (abs_le.2 ⟨by simp; linarith, by simp; linarith⟩)
  have hfinal : ∀ᶠ n : ℕ in atTop, ∀ z, ‖z - x₀‖ < ε →
      t + ρ₀ * ε / 2 ≤ (fun n => rescaledHeight φ n (X n ω)) n z := by
    filter_upwards [hQ1, hQ2, hQ3, hQ4, eventually_ge_atTop 1] with n g1 g2 g3 g4 hn1
    intro z hz
    have hz0 := abs_lt.1 ((abs_coord_le_norm (z - x₀) 0).trans_lt hz)
    have hz1 := abs_lt.1 ((abs_coord_le_norm (z - x₀) 1).trans_lt hz)
    simp only [PiLp.sub_apply] at hz0 hz1
    have hsq : 0 < Real.sqrt n := Real.sqrt_pos.2 (by exact_mod_cast hn1)
    have hmin := hmono φ (X n ω) (hfinω n) p hp z _ _ _ _
      (PlanarNorm.mem_vadd_interior_flatCone_of_lt (y := pt ((a₁ + 3 * ε : ℚ) : ℝ) ((a₂ + 3 * ε : ℚ) : ℝ))
        hQ (by simp; linarith) (by simp; linarith))
      (PlanarNorm.mem_vadd_neg_interior_flatCone_of_lt (y := pt ((a₁ - 3 * ε : ℚ) : ℝ) ((a₂ - 3 * ε : ℚ) : ℝ))
        hQ (by simp; linarith) (by simp; linarith))
      (PlanarNorm.mem_vadd_interior_facetCone_of_lt (y := pt ((a₁ - 3 * ε : ℚ) : ℝ) ((a₂ + 3 * ε : ℚ) : ℝ))
        hp hQ (by simp; linarith) (by simp; linarith))
      (PlanarNorm.mem_vadd_neg_interior_facetCone_of_lt (y := pt ((a₁ + 3 * ε : ℚ) : ℝ) ((a₂ - 3 * ε : ℚ) : ℝ))
        hp hQ (by simp; linarith) (by simp; linarith))
    have hz' := le_heightReal_of_min_height_le (hfinω n) hmin g1 g2 g3 g4
    show t + ρ₀ * ε / 2 ≤ rescaledHeight φ n (X n ω) z
    rw [rescaledHeight_eq_div_sqrt, le_div_iff₀ hsq]
    have : (t + ρ₀ * ε / 2) * Real.sqrt n ≤ (t - 13 * (ρ₀ / 40) * ε + ρ₀ * ε) * Real.sqrt n :=
      mul_le_mul_of_nonneg_right (by linarith) hsq.le
    linarith
  have hlow := le_lowerHalfRelaxedLimit_of_eventually (u := fun n => rescaledHeight φ n (X n ω))
    (by exact_mod_cast hε0) hfinal
  have hcontra : ((t + ρ₀ * ε / 2 : ℝ) : EReal) ≤ (t : EReal) := hlow.trans heq.symm.le
  have := EReal.coe_le_coe_iff.1 hcontra
  linarith

/-! ## The normal form `Q_{p'} = [0, ∞)²` -/

namespace PlanarNorm

variable (φ : PlanarNorm) (M : Plane ≃ₗ[ℝ] Plane) {p p' : Plane}

/-- The dual norm of `φ ∘ M` at `p'` (with `⟨p', y⟩ = ⟨p, M y⟩`) is `φ*(p)`. -/
lemma dualNorm_compLinearEquiv (hp' : ∀ y, ⟪p', y⟫_ℝ = ⟪p, M y⟫_ℝ) :
    (φ.compLinearEquiv M).dualNorm p' = φ.dualNorm p := by
  unfold dualNorm
  congr 1
  ext s
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact ⟨M q, by simpa using hq, by simp [compLinearEquiv_apply, hp']⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨M.symm z, by simpa using hz, by simp [compLinearEquiv_apply, hp']⟩

/-- The facet cone of `φ ∘ M` at `p'` (with `⟨p', y⟩ = ⟨p, M y⟩`) is `M^{-1}(𝒬_p)`. -/
lemma facetCone_compLinearEquiv (hp' : ∀ y, ⟪p', y⟫_ℝ = ⟪p, M y⟫_ℝ) :
    (φ.compLinearEquiv M).facetCone p' = M ⁻¹' φ.facetCone p := by
  ext q
  show ⟪q, p'⟫_ℝ = φ (M q) ↔ ⟪M q, p⟫_ℝ = φ (M q)
  rw [real_inner_comm, hp', real_inner_comm]

/-- `p ∈ 𝒩*(φ)` gives `p' ∈ 𝒩*(φ ∘ M)` (with `⟨p', y⟩ = ⟨p, M y⟩`). -/
lemma mem_cornerSet_compLinearEquiv (hp' : ∀ y, ⟪p', y⟫_ℝ = ⟪p, M y⟫_ℝ) (hp : p ∈ φ.cornerSet) :
    p' ∈ (φ.compLinearEquiv M).cornerSet := by
  obtain ⟨h1, hns⟩ := hp
  have h1' : (φ.compLinearEquiv M).dualNorm p' = 1 := (φ.dualNorm_compLinearEquiv M hp').trans h1
  refine ⟨h1', ?_⟩
  rw [(φ.compLinearEquiv M).subdiff_dualNorm_eq h1']
  rw [φ.subdiff_dualNorm_eq h1] at hns
  intro hsub
  apply hns
  intro a ha b hb
  have hmem : ∀ c ∈ {q : Plane | φ q = 1 ∧ ⟪p, q⟫_ℝ = 1},
      M.symm c ∈ {q : Plane | (φ.compLinearEquiv M) q = 1 ∧ ⟪p', q⟫_ℝ = 1} := fun c hc =>
    ⟨by simpa [compLinearEquiv_apply] using hc.1, by rw [hp']; simpa using hc.2⟩
  have := hsub (hmem a ha) (hmem b hb)
  simpa using congrArg M this

end PlanarNorm

/-- `‖x‖ = 1` when `x₁² + x₂² = 1`. -/
lemma norm_eq_one_of_coord {x : Plane} (h : x 0 * x 0 + x 1 * x 1 = 1) : ‖x‖ = 1 := by
  have h2 := norm_sq_eq_coord x
  rw [h] at h2
  have := norm_nonneg x
  nlinarith [sq_nonneg (‖x‖ - 1), sq_nonneg (‖x‖ + 1)]

/-- **`Lemma73NormalFormStep`**: with `T = L_{Q_p}` (eq.
`eq:q-linear-map`; `T(w_p) = e₁`, `T(v_p) = e₂`) and `p' = (⟨p, w_p⟩, ⟨p, v_p⟩)`, `p'` is a corner of
`φ ∘ T^{-1}` with `𝒬_{p'} = T(𝒬_p) = cone{e₂, -e₁}`, so `(w_{p'}, v_{p'}) = (e₁, e₂)` and `Q_{p'} = [0, ∞)²`. -/
theorem lemma73NormalFormStep_holds : Lemma73NormalFormStep := by
  intro φ p hp
  obtain ⟨hw1, hv1, hcross, hfacet⟩ := φ.isFlatConeBasis_flatW_flatV hp
  have hc : cross (φ.flatW p) (φ.flatV p) ≠ 0 := hcross.ne'
  set w := φ.flatW p with hwdef
  set v := φ.flatV p with hvdef
  set e : Plane ≃ₗ[ℝ] Plane := qLinearEquiv hc with hedef
  refine ⟨e.symm.toContinuousLinearEquiv, pt ⟪p, w⟫_ℝ ⟪p, v⟫_ℝ, ?_⟩
  have hTe : (e.symm.toContinuousLinearEquiv).toLinearEquiv.symm = e := by
    ext z
    rfl
  rw [hTe]
  have hp' : ∀ y, ⟪pt ⟪p, w⟫_ℝ ⟪p, v⟫_ℝ, y⟫_ℝ = ⟪p, e y⟫_ℝ := fun y => by
    rw [inner_eq_coord (pt _ _) y, hedef, qLinearEquiv_apply, inner_add_right, real_inner_smul_right,
      real_inner_smul_right, pt_zero, pt_one]
    ring
  have hp'' := φ.mem_cornerSet_compLinearEquiv e hp' hp
  have he10 : e (pt 1 0) = w := by
    rw [hedef, qLinearEquiv_apply, pt_zero, pt_one, one_smul, zero_smul, add_zero]
  have he01 : e (pt 0 1) = v := by
    rw [hedef, qLinearEquiv_apply, pt_zero, pt_one, one_smul, zero_smul, zero_add]
  have hbasis : (φ.compLinearEquiv e).IsFlatConeBasis (pt ⟪p, w⟫_ℝ ⟪p, v⟫_ℝ) (pt 1 0) (pt 0 1) := by
    refine ⟨norm_eq_one_of_coord (by simp), norm_eq_one_of_coord (by simp), by simp [cross], ?_⟩
    rw [φ.facetCone_compLinearEquiv e hp', hfacet]
    ext y
    simp only [Set.mem_preimage, Set.mem_setOf_eq]
    constructor
    · rintro ⟨c, d, hc0, hd0, hy⟩
      refine ⟨c, d, hc0, hd0, e.injective ?_⟩
      rw [hy, map_sub, map_smul, map_smul, he10, he01]
    · rintro ⟨c, d, hc0, hd0, rfl⟩
      exact ⟨c, d, hc0, hd0, by rw [map_sub, map_smul, map_smul, he10, he01]⟩
  obtain ⟨hW, hV⟩ := hbasis.unique ((φ.compLinearEquiv e).isFlatConeBasis_flatW_flatV hp'')
  refine ⟨hp'', ?_⟩
  ext y
  simp only [PlanarNorm.flatCone, hW, hV, upperRightQuadrant, Set.mem_setOf_eq]
  constructor
  · rintro ⟨a, b, ha, hb, rfl⟩
    simp only [PiLp.add_apply, PiLp.smul_apply, pt_zero, pt_one, smul_eq_mul]
    constructor <;> linarith
  · rintro ⟨h0, h1⟩
    refine ⟨y 0, y 1, h0, h1, ?_⟩
    rw [plane_ext_iff]
    simp

/-! ## The change of variables for the intensity -/

/-- **`Lemma73IntensityStep`** (change of variables): `T_*(n f(x) 1_U(x) dx) = n c f(T^{-1} z) 1_{T(U)}(z) dz`
with `c = |det T|⁻¹` (Lebesgue measure: `T_* λ = |det T|⁻¹ λ`). -/
theorem lemma73IntensityStep_holds : Lemma73IntensityStep := by
  intro T
  have hdet : LinearMap.det (T.toLinearEquiv : Plane →ₗ[ℝ] Plane) ≠ 0 := T.toLinearEquiv.isUnit_det'.ne_zero
  set c := |(LinearMap.det (T.toLinearEquiv : Plane →ₗ[ℝ] Plane))⁻¹| with hcdef
  refine ⟨c, abs_pos.2 (inv_ne_zero hdet), fun U f hU n => ?_⟩
  have hTm : Measurable T := T.continuous.measurable
  have hvol : Measure.map T volume = ENNReal.ofReal c • (volume : Measure Plane) :=
    Measure.map_linearMap_addHaar_eq_smul_addHaar volume hdet
  let em : Plane ≃ᵐ Plane := T.toHomeomorph.toMeasurableEquiv
  have hem : ⇑em = ⇑T := rfl
  have hTU : MeasurableSet (T '' U) := (T.isOpenMap U hU).measurableSet
  ext S hS
  rw [Measure.map_apply hTm hS, poissonIntensity_apply _ _ (hTm hS), poissonIntensity_apply _ _ hS,
    inter_comm (T ⁻¹' S) U, inter_comm S (T '' U), ← setLIntegral_indicator hU.measurableSet,
    ← setLIntegral_indicator hTU]
  set F : Plane → ℝ≥0∞ := (T '' U).indicator (fun z => ENNReal.ofReal ((n : ℝ) * f (T.symm z))) with hF
  have hcomp : ∀ x, U.indicator (fun x => ENNReal.ofReal ((n : ℝ) * f x)) x = F (T x) := fun x => by
    by_cases hx : x ∈ U
    · rw [indicator_of_mem hx, hF, indicator_of_mem (mem_image_of_mem T hx), T.symm_apply_apply]
    · rw [indicator_of_notMem hx, hF, indicator_of_notMem fun h => hx (T.injective.mem_set_image.1 h)]
  have hRHS : ∀ z, (T '' U).indicator (fun z => ENNReal.ofReal ((n : ℝ) * (c * f (T.symm z)))) z =
      ENNReal.ofReal c * F z := fun z => by
    by_cases hz : z ∈ T '' U
    · rw [indicator_of_mem hz, hF, indicator_of_mem hz, ← ENNReal.ofReal_mul (abs_nonneg _)]
      congr 1
      ring
    · rw [indicator_of_notMem hz, hF, indicator_of_notMem hz, mul_zero]
  simp_rw [hcomp, hRHS]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have h1 : ∫⁻ z in S, F z ∂(Measure.map T volume) = ∫⁻ x in T ⁻¹' S, F (T x) := by
    rw [← hem, MeasurableEquiv.restrict_map, lintegral_map_equiv]
  rw [← h1, hvol, Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul]

/-! ## Lemma 7.3 -/

/-- **Lemma 7.3** (`lemma:degenerate-directions-nonzero`),
unconditionally: from Corollary 2.3 (`cor23`), Lemma 6.2 (`lemma62`), Theorem 2.1 (`thm21`) and the steps of
Lemma 7.4 (`ParetoPeeling.Proofs.Sec7.BoxGrowth`). -/
theorem lemma73 : Lemma73NonzeroStmt.{u} :=
  lemma73_of_steps cor23 lemma73NormalFormStep_holds lemma73IntensityStep_holds
    (lemma73QuadrantStep_of_lemma74Monotone
      (lemma74Monotone_of_steps (lemma74ConeMonotoneStep_of_lemma62_thm21 (lemma62 thm21) thm21)
        (lemma74ConePeelStep_of_lemma62 (lemma62 thm21)) lemma74CellCountStep_holds)
      (lemma74ConeMonotoneStep_of_lemma62_thm21 (lemma62 thm21) thm21))

end ParetoPeeling
