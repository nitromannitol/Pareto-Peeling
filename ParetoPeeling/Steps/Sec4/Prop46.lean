import ParetoPeeling.Statements.Section4
import ParetoPeeling.Infra.NormGeometry

/-!
# Proposition 4.6: steps

Proposition 4.6 (`prop:counterexample`): for `U = (-1, 1)²`,
`φ(x) = max(√2 |x₁|, ‖x‖₂)` and `f ≡ 1`, `U` is not compatible with `φ` and eq. `eq:eikonal` has no viscosity
solution. It is reduced here to two steps and Lemma 4.4 (`Lemma44ComparisonStmt`, proved as `lemma44_comparison`):

* `Prop46FlatBasisStep`: every flat-cone basis `(w, v)` of eq. `eq:normball-facets` for `φ` is
  `v = α (s, t)`, `w = β (-s, t)` with `α, β > 0` and `s² = t² = 1/2`. (The unit sphere `{φ = 1}` contains a
  segment only on the lines `x₁ = ±1/√2`, and the facet cone `𝒬_p` contains both endpoints `(±1/√2, ±1/√2)` of
  the facet.) Consequences: `H̄_φ(ξ) ≤ ξ₂²/2`
  (`effHamiltonian_counterexampleNorm_le`; the paper's formula is
  `H̄_φ(ξ) = max(0, (ξ₂² - ξ₁²)/2)`), and every flat cone `Q_p`, `p ∈ 𝒩*`, contains a vector with
  positive first coordinate, so no convex cone supporting `U` at `(-1, 0)` contains it.
* `Prop46TestGradientStep`: if a smooth `ψ` touches `w_N(x) = ½ min(N(1 - |x₁|), 1 - |x₂|)` from above at `x₀`,
  then `|∂₂ψ(x₀)| ≤ ½` (`w_N` is `½`-Lipschitz in `x₂`).

Remark on the proof; the statement is the printed one.
The paper compares the solution `u` with the viscosity solutions `u_N` of
`H̃_N(Du_N) = 1` (`H̃_N(p) = max(2|p₁|/N, 2|p₂|)`), using their representation as distance functions (cited from
the Hamilton-Jacobi literature) to evaluate `u_N(-1 + 1/N, 0) = ½`. Here `u_N = w_N` is written
explicitly and only its subsolution property for `H̄_φ ≤ 1` is used: `H̄_φ(Dψ(x₀)) ≤ ∂₂ψ(x₀)²/2 ≤ 1/8`.
Lemma 4.4 gives `w_N ≤ u` in `U`, so `u(-1 + 1/N, 0) ≥ ½` for all `N`, contradicting `u(-1, 0) = 0` and the
continuity of `u` on `Ū`.
-/

open MeasureTheory Filter Set Topology
open scoped InnerProductSpace

namespace ParetoPeeling

/-- The subsolution `w_N(x) = ½ min(N(1 - |x₁|), 1 - |x₂|)` used in the proof of Proposition 4.6
(where it appears as `u_N`), written with four affine functions:
`w_N(x) = ½ min(min(N(1 + x₁), N(1 - x₁)), min(1 + x₂, 1 - x₂))`. -/
noncomputable def counterexampleSubsolution (N : ℝ) (x : Plane) : ℝ :=
  (1 / 2) * min (min (N * (1 + x 0)) (N * (1 - x 0))) (min (1 + x 1) (1 - x 1))

/-- Step (flat-cone bases of the norm of Proposition 4.6): every basis `(w, v)` of
eq. `eq:normball-facets` for `φ(x) = max(√2 |x₁|, ‖x‖₂)` is `v = α (s, t)`, `w = β (-s, t)`, `α, β > 0`,
`2s² = 2t² = 1`. -/
def Prop46FlatBasisStep : Prop :=
  ∀ p w v : Plane, counterexampleNorm.IsFlatConeBasis p w v →
    ∃ s t α β : ℝ, 0 < α ∧ 0 < β ∧ 2 * s ^ 2 = 1 ∧ 2 * t ^ 2 = 1 ∧ v = α • pt s t ∧ w = β • pt (-s) t

/-- Step (test functions of the subsolution `w_N`): a smooth `ψ` touching `w_N` from above at `x₀`
has `|∂₂ψ(x₀)| ≤ ½`. -/
def Prop46TestGradientStep : Prop :=
  ∀ (N : ℝ) (x₀ : Plane) (ψ : Plane → ℝ), IsSmoothTestFunctionAt ψ x₀ →
    TouchesFromAbove ψ (counterexampleSubsolution N) x₀ → |gradient ψ x₀ 1| ≤ 1 / 2

/-- The term of eq. `eq:effective-hamiltonian` for a flat-cone basis of the norm of Proposition 4.6:
`⟨ξ, v⟩⟨ξ, w⟩ / |v × w| = (ξ₂² - ξ₁²)/2 ≤ ξ₂²/2`. -/
lemma counterexample_term_le (hflat : Prop46FlatBasisStep) {p w v : Plane}
    (h : counterexampleNorm.IsFlatConeBasis p w v) (ξ : Plane) :
    ⟪ξ, v⟫_ℝ * ⟪ξ, w⟫_ℝ / |cross v w| ≤ ξ 1 ^ 2 / 2 := by
  obtain ⟨s, t, α, β, hα, hβ, hs, ht, rfl, rfl⟩ := hflat p w v h
  have hst : |s * t| = 1 / 2 := by
    have h2 : |s * t| ^ 2 = 1 / 4 := by rw [sq_abs, mul_pow]; nlinarith
    nlinarith [abs_nonneg (s * t)]
  have hcross : |cross (α • pt s t) (β • pt (-s) t)| = α * β := by
    have : cross (α • pt s t) (β • pt (-s) t) = 2 * (α * β) * (s * t) := by
      simp only [cross, PiLp.smul_apply, smul_eq_mul, pt_zero, pt_one]; ring
    rw [this, abs_mul, abs_of_pos (by have := mul_pos hα hβ; linarith), hst]; ring
  have hnum : ⟪ξ, α • pt s t⟫_ℝ * ⟪ξ, β • pt (-s) t⟫_ℝ = α * β * (ξ 1 ^ 2 * t ^ 2 - ξ 0 ^ 2 * s ^ 2) := by
    simp only [inner_eq_coord, PiLp.smul_apply, smul_eq_mul, pt_zero, pt_one]; ring
  rw [hcross, hnum, div_le_iff₀ (mul_pos hα hβ)]
  have hs' : s ^ 2 = 1 / 2 := by linarith
  have ht' : t ^ 2 = 1 / 2 := by linarith
  rw [hs', ht']
  nlinarith [mul_nonneg (mul_pos hα hβ).le (sq_nonneg (ξ 0))]

/-- `H̄_φ(ξ) ≤ ξ₂²/2` for the norm of Proposition 4.6 (the paper's formula is
`H̄_φ(ξ) = max(0, (ξ₂² - ξ₁²)/2)`). -/
lemma effHamiltonian_counterexampleNorm_le (hflat : Prop46FlatBasisStep) (ξ : Plane) :
    counterexampleNorm.effHamiltonian ξ ≤ ξ 1 ^ 2 / 2 := by
  have hE : counterexampleNorm.effHamiltonianE ξ ≤ ((ξ 1 ^ 2 / 2 : ℝ) : EReal) := by
    unfold PlanarNorm.effHamiltonianE
    refine max_le (iSup₂_le fun p hp => ?_) (EReal.coe_nonneg.mpr (by positivity))
    exact EReal.coe_le_coe_iff.mpr
      (counterexample_term_le hflat (PlanarNorm.isFlatConeBasis_flatW_flatV hp) ξ)
  have h0 : (0 : EReal) ≤ counterexampleNorm.effHamiltonianE ξ := by
    unfold PlanarNorm.effHamiltonianE; exact le_max_right _ _
  calc counterexampleNorm.effHamiltonian ξ ≤ ((ξ 1 ^ 2 / 2 : ℝ) : EReal).toReal :=
        EReal.toReal_le_toReal hE (ne_bot_of_le_ne_bot EReal.zero_ne_bot h0) (EReal.coe_ne_top _)
    _ = ξ 1 ^ 2 / 2 := EReal.toReal_coe _

/-- Every flat cone `Q_p`, `p ∈ 𝒩*`, of the norm of Proposition 4.6 contains a vector with positive first
coordinate. -/
lemma exists_mem_flatCone_counterexample (hflat : Prop46FlatBasisStep) {p : Plane}
    (hp : p ∈ counterexampleNorm.cornerSet) : ∃ u ∈ counterexampleNorm.flatCone p, 0 < u 0 := by
  obtain ⟨s, t, α, β, hα, hβ, hs, -, hv, hw⟩ :=
    hflat p _ _ (PlanarNorm.isFlatConeBasis_flatW_flatV hp)
  have hs0 : s ≠ 0 := by rintro rfl; norm_num at hs
  rcases hs0.lt_or_gt with hneg | hpos
  · refine ⟨counterexampleNorm.flatW p, ⟨1, 0, zero_le_one, le_rfl, by simp⟩, ?_⟩
    rw [hw]; simp only [PiLp.smul_apply, smul_eq_mul, pt_zero]; exact mul_pos hβ (neg_pos.mpr hneg)
  · refine ⟨counterexampleNorm.flatV p, ⟨0, 1, le_rfl, zero_le_one, by simp⟩, ?_⟩
    rw [hv]; simp only [PiLp.smul_apply, smul_eq_mul, pt_zero]; exact mul_pos hα hpos

lemma isOpen_openSquare : IsOpen openSquare := by
  have hc : ∀ i : Fin 2, Continuous fun x : Plane => x i := fun i => (EuclideanSpace.proj i).continuous
  exact (isOpen_Ioo.preimage (hc 0)).inter (isOpen_Ioo.preimage (hc 1))

lemma isBounded_openSquare : Bornology.IsBounded openSquare := by
  refine (Metric.isBounded_closedBall (x := (0 : Plane)) (r := 2)).subset fun x hx => ?_
  obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ := hx
  rw [Metric.mem_closedBall, dist_zero_right]
  have hsq := norm_sq_eq_coord x
  nlinarith [norm_nonneg x]

/-- The boundary point `(-1, 0)` of `U = (-1, 1)²` is the limit of the points `x_N = (-1 + 1/(N+1), 0) ∈ U`. -/
lemma tendsto_counterexamplePoint :
    Tendsto (fun n : ℕ => pt (-1 + 1 / ((n : ℝ) + 1)) 0) atTop (𝓝 (pt (-1) 0)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h : ∀ n : ℕ, ‖pt (-1 + 1 / ((n : ℝ) + 1)) 0 - pt (-1) 0‖ = 1 / ((n : ℝ) + 1) := by
    intro n
    have hsq := norm_sq_eq_coord (pt (-1 + 1 / ((n : ℝ) + 1)) 0 - pt (-1) 0)
    simp only [PiLp.sub_apply, pt_zero, pt_one] at hsq
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    have := norm_nonneg (pt (-1 + 1 / ((n : ℝ) + 1)) 0 - pt (-1) 0)
    nlinarith
  simp only [h]
  exact tendsto_one_div_add_atTop_nhds_zero_nat

lemma counterexamplePoint_mem (n : ℕ) : pt (-1 + 1 / ((n : ℝ) + 1)) 0 ∈ openSquare := by
  have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  have hle : 1 / ((n : ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  simp only [openSquare, mem_setOf_eq, mem_Ioo, pt_zero, pt_one]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

lemma mem_frontier_openSquare : pt (-1) 0 ∈ frontier openSquare := by
  rw [isOpen_openSquare.frontier_eq]
  refine ⟨mem_closure_of_tendsto tendsto_counterexamplePoint
    (Eventually.of_forall counterexamplePoint_mem), fun h => ?_⟩
  simp only [openSquare, mem_setOf_eq, mem_Ioo, pt_zero] at h
  exact lt_irrefl _ h.1.1

/-- `U = (-1, 1)²` is not compatible with `φ`: no convex cone supporting `U` at `(-1, 0)` contains a
flat cone `Q_p`. -/
theorem not_isCompatible_counterexample (hflat : Prop46FlatBasisStep) :
    ¬ IsCompatible counterexampleNorm openSquare := by
  intro hC
  obtain ⟨Q, ⟨hQc, -, hQs⟩, p, hp, hpQ⟩ := hC _ mem_frontier_openSquare
  obtain ⟨u, hu, hu0⟩ := exists_mem_flatCone_counterexample hflat hp
  set τ : ℝ := 1 / (|u 0| + |u 1| + 1) with hτ
  have hτpos : 0 < τ := by positivity
  have hτ0 : τ * u 0 < 1 := by
    rw [hτ, one_div_mul_eq_div, div_lt_one (by positivity)]
    linarith [le_abs_self (u 0), abs_nonneg (u 1)]
  have hτ1 : τ * |u 1| < 1 := by
    rw [hτ, one_div_mul_eq_div, div_lt_one (by positivity)]
    linarith [abs_nonneg (u 0)]
  have hmemQ : τ • u ∈ Q := hQc.2.2 τ hτpos.le u (hpQ hu)
  have hyU : pt (-1) 0 + τ • u ∈ openSquare := by
    have h1' : |τ * u 1| < 1 := by rw [abs_mul, abs_of_pos hτpos]; exact hτ1
    obtain ⟨hl, hr⟩ := abs_lt.mp h1'
    have hp0 : 0 < τ * u 0 := mul_pos hτpos hu0
    simp only [openSquare, mem_setOf_eq, mem_Ioo, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, pt_zero,
      pt_one]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  have hfr : pt (-1) 0 + τ • u ∈ frontier openSquare :=
    hQs ⟨Set.vadd_mem_vadd_set hmemQ, subset_closure hyU⟩
  rw [isOpen_openSquare.frontier_eq] at hfr
  exact hfr.2 hyU

/-- `w_N` is `½`-Lipschitz in the second coordinate: `w_N(x + t e₂) ≥ w_N(x) - |t|/2`. -/
lemma counterexampleSubsolution_vert (N : ℝ) (x : Plane) (t : ℝ) :
    counterexampleSubsolution N x - |t| / 2 ≤ counterexampleSubsolution N (x + t • pt 0 1) := by
  simp only [counterexampleSubsolution, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, pt_zero, pt_one,
    mul_zero, add_zero, mul_one]
  set M := min (N * (1 + x 0)) (N * (1 - x 0))
  have h1 : min M (min (1 + x 1) (1 - x 1)) - |t| ≤ M := by
    have := min_le_left M (min (1 + x 1) (1 - x 1)); linarith [abs_nonneg t]
  have h2 : min M (min (1 + x 1) (1 - x 1)) - |t| ≤ 1 + (x 1 + t) := by
    have := min_le_right M (min (1 + x 1) (1 - x 1))
    have := min_le_left (1 + x 1) (1 - x 1); linarith [neg_abs_le t]
  have h3 : min M (min (1 + x 1) (1 - x 1)) - |t| ≤ 1 - (x 1 + t) := by
    have := min_le_right M (min (1 + x 1) (1 - x 1))
    have := min_le_right (1 + x 1) (1 - x 1); linarith [le_abs_self t]
  have := le_min h1 (le_min h2 h3)
  linarith

lemma continuous_counterexampleSubsolution (N : ℝ) : Continuous (counterexampleSubsolution N) := by
  have hc : ∀ i : Fin 2, Continuous fun x : Plane => x i := fun i => (EuclideanSpace.proj i).continuous
  exact continuous_const.mul ((((continuous_const.mul (continuous_const.add (hc 0))).min
    (continuous_const.mul (continuous_const.sub (hc 0)))).min
    ((continuous_const.add (hc 1)).min (continuous_const.sub (hc 1)))))

/-- `w_N` is a viscosity subsolution of `H̄_φ(Dw) ≤ 1` in `U`: `H̄_φ(Dψ(x₀)) ≤ ∂₂ψ(x₀)²/2 ≤ 1/8`. -/
theorem counterexampleSubsolution_isViscositySubsolution (hflat : Prop46FlatBasisStep)
    (hgrad : Prop46TestGradientStep) (N : ℝ) :
    IsViscositySubsolution counterexampleNorm.effHamiltonian (fun _ => 1) openSquare
      (counterexampleSubsolution N) := by
  refine ⟨(continuous_counterexampleSubsolution N).continuousOn.upperSemicontinuousOn,
    fun x₀ _ ψ hψ htouch => ?_⟩
  show _ ≤ (1 : ℝ)
  have hg := hgrad N x₀ ψ hψ htouch
  have hsq : gradient ψ x₀ 1 ^ 2 ≤ 1 / 4 := by
    rw [← sq_abs]; nlinarith [abs_nonneg (gradient ψ x₀ 1)]
  linarith [effHamiltonian_counterexampleNorm_le hflat (gradient ψ x₀)]

/-- `w_N ≤ 0` off `U`. -/
lemma counterexampleSubsolution_nonpos_of_not_mem {N : ℝ} (hN : 0 ≤ N) {x : Plane} (hx : x ∉ openSquare) :
    counterexampleSubsolution N x ≤ 0 := by
  unfold counterexampleSubsolution
  simp only [openSquare, mem_setOf_eq, mem_Ioo, not_and_or, not_lt] at hx
  rcases hx with (h | h) | (h | h)
  · have : min (min (N * (1 + x 0)) (N * (1 - x 0))) (min (1 + x 1) (1 - x 1)) ≤ 0 :=
      (min_le_left _ _).trans ((min_le_left _ _).trans (mul_nonpos_of_nonneg_of_nonpos hN (by linarith)))
    linarith
  · have : min (min (N * (1 + x 0)) (N * (1 - x 0))) (min (1 + x 1) (1 - x 1)) ≤ 0 :=
      (min_le_left _ _).trans ((min_le_right _ _).trans (mul_nonpos_of_nonneg_of_nonpos hN (by linarith)))
    linarith
  · have : min (min (N * (1 + x 0)) (N * (1 - x 0))) (min (1 + x 1) (1 - x 1)) ≤ 0 :=
      (min_le_right _ _).trans ((min_le_left _ _).trans (by linarith))
    linarith
  · have : min (min (N * (1 + x 0)) (N * (1 - x 0))) (min (1 + x 1) (1 - x 1)) ≤ 0 :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (by linarith))
    linarith

/-- `w_N(x_N) ≥ ½` at `x_N = (-1 + 1/N, 0)`, `N = n + 1`. -/
lemma counterexampleSubsolution_point (n : ℕ) :
    1 / 2 ≤ counterexampleSubsolution ((n : ℝ) + 1) (pt (-1 + 1 / ((n : ℝ) + 1)) 0) := by
  unfold counterexampleSubsolution
  simp only [pt_zero, pt_one, add_zero, sub_zero]
  have hN : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have h1 : ((n : ℝ) + 1) * (1 + (-1 + 1 / ((n : ℝ) + 1))) = 1 := by field_simp; ring
  have h2 : 1 ≤ ((n : ℝ) + 1) * (1 - (-1 + 1 / ((n : ℝ) + 1))) := by
    have : ((n : ℝ) + 1) * (1 - (-1 + 1 / ((n : ℝ) + 1))) = 2 * ((n : ℝ) + 1) - 1 := by field_simp; ring
    rw [this]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have : 1 ≤ min (min (((n : ℝ) + 1) * (1 + (-1 + 1 / ((n : ℝ) + 1))))
      (((n : ℝ) + 1) * (1 - (-1 + 1 / ((n : ℝ) + 1))))) (min 1 1) :=
    le_min (le_min h1.ge h2) (le_min le_rfl le_rfl)
  linarith

/-- **Proposition 4.6** from its two steps and Lemma 4.4. -/
theorem prop46_of_steps (hflat : Prop46FlatBasisStep) (hgrad : Prop46TestGradientStep)
    (h44 : Lemma44ComparisonStmt) : Prop46CounterexampleStmt := by
  refine ⟨not_isCompatible_counterexample hflat, ?_⟩
  rintro ⟨u, hucont, ⟨-, -, husup⟩, hu0⟩
  have hge : ∀ n : ℕ, 1 / 2 ≤ u (pt (-1 + 1 / ((n : ℝ) + 1)) 0) := by
    intro n
    have hN : (0 : ℝ) ≤ (n : ℝ) + 1 := by positivity
    have hcmp := h44 counterexampleNorm openSquare (fun _ => 1) isOpen_openSquare isBounded_openSquare
      (fun _ _ => one_pos) continuousOn_const (counterexampleSubsolution ((n : ℝ) + 1)) u
      (continuous_counterexampleSubsolution _).continuousOn.upperSemicontinuousOn
      hucont.lowerSemicontinuousOn
      (counterexampleSubsolution_isViscositySubsolution hflat hgrad _) husup
      (fun x hx => by
        rw [hu0 x hx]
        refine counterexampleSubsolution_nonpos_of_not_mem hN fun hxU => ?_
        rw [isOpen_openSquare.frontier_eq] at hx
        exact hx.2 hxU)
      _ (counterexamplePoint_mem n)
    exact (counterexampleSubsolution_point n).trans hcmp
  have hlim : Tendsto (fun n : ℕ => u (pt (-1 + 1 / ((n : ℝ) + 1)) 0)) atTop (𝓝 0) := by
    have hc := (hucont (pt (-1) 0) (frontier_subset_closure mem_frontier_openSquare)).tendsto
    rw [hu0 _ mem_frontier_openSquare] at hc
    exact hc.comp (tendsto_nhdsWithin_iff.mpr ⟨tendsto_counterexamplePoint,
      Eventually.of_forall fun n => subset_closure (counterexamplePoint_mem n)⟩)
  have := ge_of_tendsto hlim (Eventually.of_forall hge)
  norm_num at this

end ParetoPeeling
