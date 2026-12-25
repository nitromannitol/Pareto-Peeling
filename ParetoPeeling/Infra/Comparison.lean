import ParetoPeeling.Defs.Viscosity

/-! # Comparison with a strict subsolution: doubling of variables

Generic viscosity infrastructure for the first-order equation `H(Du) = f` in an open, bounded set `U ⊆ ℝ²`, with an
arbitrary `H : ℝ² → ℝ`, used in the proof of Lemma 4.4 (`lemma:comparison-principle`),
where the paper refers to the "strict comparison" of
Crandall-Ishii-Lions (`crandall1992user`, Section 3) without a theorem number. It is proved here, not cited.

* `hasGradientAt_const_add_mul_norm_sub_sq`, `isSmoothTestFunctionAt_const_add_mul_norm_sub_sq`: the quadratic test
  functions `x ↦ c + (t/2) |x - a|²` of the doubling of variables.
* `IsViscositySubsolution.const_mul`: if `H(t ξ) = t² H(ξ)` and `t > 0`, then `H(D(t w)) ≤ t² f` whenever
  `H(Dw) ≤ f` (the scaling `w^ε = (1 - ε) w`, for `H` positively homogeneous of degree 2).
* `upperSemicontinuousOn_doubling`: `Φ(x, y) = w(x) - v(y) - q(x, y)` is upper semicontinuous on `K × K`.
* `le_of_isMaxOn_doubling`: at a maximum point `(x₁, y₁)` of `Φ(x, y) = w(x) - v(y) - (t/2) |x - y|²` lying in
  `U × U`, the sub- and supersolution tests with the same gradient `p = t (x₁ - y₁)` give `f(y₁) ≤ g(x₁)`.
* `sub_le_of_isViscositySubsolution_of_lt` (strict comparison): if `H(Dw) ≤ g`, `H(Dv) ≥ f` in `U` with `f`, `g`
  continuous in `U` and `g < f` in `U`, `w ∈ USC(Ū)`, `v ∈ LSC(Ū)`, then `sup_Ū (w - v) ≤ sup_∂U (w - v)`, in the
  form: `w - v ≤ c` on `∂U` implies `w - v ≤ c` on `Ū`.

No continuity of `H` is used: at a maximum point of `Φ` both tests are applied with the same gradient `p`, so
`f(y₁) ≤ H(p) ≤ g(x₁)`, and only the continuity of `f` and `g` at the limit point is needed.
-/

open Filter Set Topology Metric
open scoped ContDiff InnerProductSpace

namespace ParetoPeeling

/-! ## Quadratic test functions -/

/-- The quadratic `x ↦ c + (t/2) |x - a|²` has gradient `t (x₀ - a)` at `x₀`. -/
lemma hasGradientAt_const_add_mul_norm_sub_sq (c t : ℝ) (a x₀ : Plane) :
    HasGradientAt (fun x => c + t / 2 * ‖x - a‖ ^ 2) (t • (x₀ - a)) x₀ := by
  rw [hasGradientAt_iff_hasFDerivAt]
  refine ((((hasFDerivAt_id x₀).sub_const a).norm_sq.const_mul (t / 2)).const_add c).congr_fderiv ?_
  ext y
  simp
  ring

/-- The quadratic `x ↦ c + (t/2) |x - a|²` is a smooth test function at every point. -/
lemma isSmoothTestFunctionAt_const_add_mul_norm_sub_sq (c t : ℝ) (a x₀ : Plane) :
    IsSmoothTestFunctionAt (fun x => c + t / 2 * ‖x - a‖ ^ 2) x₀ :=
  ⟨univ, univ_mem, (contDiff_const.add (contDiff_const.mul
    ((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)))).contDiffOn⟩

/-! ## Scaling of subsolutions -/

/-- `t w` is upper semicontinuous on `U` if `w` is and `t > 0`. -/
lemma upperSemicontinuousOn_const_mul {w : Plane → ℝ} {U : Set Plane} {t : ℝ} (ht : 0 < t)
    (hw : UpperSemicontinuousOn w U) : UpperSemicontinuousOn (fun x => t * w x) U := by
  intro x hx y hy
  have hy' : w x < y / t := (lt_div_iff₀ ht).2 (by rw [mul_comm]; exact hy)
  filter_upwards [hw x hx _ hy'] with x' hx'
  rw [lt_div_iff₀ ht, mul_comm] at hx'
  exact hx'

/-- **Scaling of viscosity subsolutions** (`w^ε = (1 - ε) w`): if `H` is positively homogeneous of
degree 2 along `t > 0`, `H(t ξ) = t² H(ξ)`, and `H(Dw) ≤ f` in `U` in the viscosity sense, then
`H(D(t w)) ≤ t² f` in `U`. A test function `ψ` touching `t w` from above gives `ψ / t` touching `w` from above. -/
theorem IsViscositySubsolution.const_mul {H f : Plane → ℝ} {U : Set Plane} {w : Plane → ℝ} {t : ℝ}
    (ht : 0 < t) (hH : ∀ ξ, H (t • ξ) = t ^ 2 * H ξ) (hw : IsViscositySubsolution H f U w) :
    IsViscositySubsolution H (fun x => t ^ 2 * f x) U (fun x => t * w x) := by
  refine ⟨upperSemicontinuousOn_const_mul ht hw.1, fun x₀ hx₀ ψ hψ hψt => ?_⟩
  obtain ⟨V, hV, hψV⟩ := hψ
  obtain ⟨r, hr, hle, heq⟩ := hψt
  have hψ' : IsSmoothTestFunctionAt (fun x => t⁻¹ * ψ x) x₀ := ⟨V, hV, contDiffOn_const.mul hψV⟩
  have htouch : TouchesFromAbove (fun x => t⁻¹ * ψ x) w x₀ := by
    refine ⟨r, hr, fun y hy => ?_, ?_⟩
    · exact (le_inv_mul_iff₀ ht).2 (hle y hy)
    · simp only [heq]
      field_simp
  have hgrad : gradient (fun x => t⁻¹ * ψ x) x₀ = t⁻¹ • gradient ψ x₀ := by
    have hd := (IsSmoothTestFunctionAt.differentiableAt ⟨V, hV, hψV⟩).hasGradientAt
    rw [hasGradientAt_iff_hasFDerivAt] at hd
    refine HasGradientAt.gradient ?_
    rw [hasGradientAt_iff_hasFDerivAt]
    refine (hd.const_mul t⁻¹).congr_fderiv ?_
    ext y
    simp
  have h := hw.2 x₀ hx₀ _ hψ' htouch
  rw [hgrad] at h
  calc H (gradient ψ x₀) = H (t • (t⁻¹ • gradient ψ x₀)) := by
        rw [smul_smul, mul_inv_cancel₀ ht.ne', one_smul]
    _ = t ^ 2 * H (t⁻¹ • gradient ψ x₀) := hH _
    _ ≤ t ^ 2 * f x₀ := mul_le_mul_of_nonneg_left h (by positivity)

/-! ## Doubling of variables -/

/-- `Φ(x, y) = w(x) - v(y) - q(x, y)` is upper semicontinuous on `K × K` if `w ∈ USC(K)`, `v ∈ LSC(K)` and `q` is
continuous. -/
lemma upperSemicontinuousOn_doubling {w v : Plane → ℝ} {K : Set Plane} (hw : UpperSemicontinuousOn w K)
    (hv : LowerSemicontinuousOn v K) {q : Plane × Plane → ℝ} (hq : Continuous q) :
    UpperSemicontinuousOn (fun z : Plane × Plane => w z.1 - v z.2 - q z) (K ×ˢ K) := by
  intro z hz y hy
  set δ := (y - (w z.1 - v z.2 - q z)) / 3 with hδ
  have hδ0 : 0 < δ := by rw [hδ]; linarith
  have h1 : ∀ᶠ z' in 𝓝[K ×ˢ K] z, w z'.1 < w z.1 + δ :=
    ((hw z.1 hz.1).comp continuousWithinAt_fst fun z hz => hz.1) _ (show w z.1 < w z.1 + δ by linarith)
  have h2 : ∀ᶠ z' in 𝓝[K ×ˢ K] z, v z.2 - δ < v z'.2 :=
    ((hv z.2 hz.2).comp continuousWithinAt_snd fun z hz => hz.2) _ (show v z.2 - δ < v z.2 by linarith)
  have h3 : ∀ᶠ z' in 𝓝[K ×ˢ K] z, q z - δ < q z' :=
    nhdsWithin_le_nhds ((hq.tendsto z).eventually (lt_mem_nhds (by linarith)))
  filter_upwards [h1, h2, h3] with z' a b c
  linarith

/-- **Doubling of variables, the maximum-point step** (Crandall-Ishii-Lions, Section 3): if `(x₁, y₁) ∈ U × U` is a
maximum point over `K × K` of `Φ(x, y) = w(x) - v(y) - (t/2) |x - y|²`, with closed balls of radius `r > 0` around
`x₁` and `y₁` inside `K`, then `x ↦ w(x₁) - (t/2) |x₁ - y₁|² + (t/2) |x - y₁|²` touches `w` from above at `x₁`, and
`y ↦ v(y₁) + (t/2) |x₁ - y₁|² - (t/2) |y - x₁|²` touches `v` from below at `y₁`, both with gradient
`p = t (x₁ - y₁)`; so `H(Dw) ≤ g` and `H(Dv) ≥ f` give `f(y₁) ≤ H(p) ≤ g(x₁)`. -/
theorem le_of_isMaxOn_doubling {H f g : Plane → ℝ} {U K : Set Plane} {w v : Plane → ℝ}
    (hsub : IsViscositySubsolution H g U w) (hsup : IsViscositySupersolution H f U v) {t : ℝ}
    {x₁ y₁ : Plane} (hx₁ : x₁ ∈ U) (hy₁ : y₁ ∈ U) {r : ℝ} (hr : 0 < r)
    (hxK : closedBall x₁ r ⊆ K) (hyK : closedBall y₁ r ⊆ K)
    (hmax : ∀ x ∈ K, ∀ y ∈ K,
      w x - v y - t / 2 * ‖x - y‖ ^ 2 ≤ w x₁ - v y₁ - t / 2 * ‖x₁ - y₁‖ ^ 2) :
    f y₁ ≤ g x₁ := by
  have hx₁K : x₁ ∈ K := hxK (mem_closedBall_self hr.le)
  have hy₁K : y₁ ∈ K := hyK (mem_closedBall_self hr.le)
  have h1 : H (t • (x₁ - y₁)) ≤ g x₁ := by
    have h := hsub.2 x₁ hx₁ (fun x => (w x₁ - t / 2 * ‖x₁ - y₁‖ ^ 2) + t / 2 * ‖x - y₁‖ ^ 2)
      (isSmoothTestFunctionAt_const_add_mul_norm_sub_sq _ _ _ _)
      ⟨r, hr, fun y hy => by have := hmax y (hxK hy) y₁ hy₁K; dsimp only; linarith,
        by dsimp only; ring⟩
    rwa [(hasGradientAt_const_add_mul_norm_sub_sq _ _ _ _).gradient] at h
  have h2 : f y₁ ≤ H (t • (x₁ - y₁)) := by
    have h := hsup.2 y₁ hy₁ (fun y => (v y₁ + t / 2 * ‖x₁ - y₁‖ ^ 2) + -t / 2 * ‖y - x₁‖ ^ 2)
      (isSmoothTestFunctionAt_const_add_mul_norm_sub_sq _ _ _ _)
      ⟨r, hr, fun y hy => by
        have := hmax x₁ hx₁K y (hyK hy); dsimp only; rw [norm_sub_rev y x₁]; linarith,
        by dsimp only; rw [norm_sub_rev y₁ x₁]; ring⟩
    rwa [(hasGradientAt_const_add_mul_norm_sub_sq _ _ _ _).gradient, neg_smul, ← smul_neg, neg_sub] at h
  exact h2.trans h1

/-- **Strict comparison** (Crandall-Ishii-Lions, Section 3, "by strict comparison"): let `U` be
open and bounded, `f`, `g` continuous in `U` with `g < f` in `U`, `w ∈ USC(Ū)` with `H(Dw) ≤ g` in `U` and
`v ∈ LSC(Ū)` with `H(Dv) ≥ f` in `U`. Then `sup_Ū (w - v) ≤ sup_∂U (w - v)`: if `w - v ≤ c` on `∂U`, then
`w - v ≤ c` on `Ū`. No continuity or coercivity of `H` is assumed.

Proof by doubling of variables: if `w(x₀) - v(x₀) > c` with `x₀ ∈ U`, maximize
`Φ_n(x, y) = w(x) - v(y) - (n/2) |x - y|²` over `Ū × Ū`; along a subsequence the maximum points converge to some
`(xh, xh)` with `w(xh) - v(xh) ≥ w(x₀) - v(x₀) > c`, so `xh ∈ U`; `le_of_isMaxOn_doubling` gives
`f(y_n) ≤ g(x_n)`, and in the limit `f(xh) ≤ g(xh)`, a contradiction. -/
theorem sub_le_of_isViscositySubsolution_of_lt {H f g : Plane → ℝ} {U : Set Plane} (hU : IsOpen U)
    (hUb : Bornology.IsBounded U) (hf : ContinuousOn f U) (hg : ContinuousOn g U)
    (hgf : ∀ x ∈ U, g x < f x) {w v : Plane → ℝ} (hw : UpperSemicontinuousOn w (closure U))
    (hv : LowerSemicontinuousOn v (closure U)) (hsub : IsViscositySubsolution H g U w)
    (hsup : IsViscositySupersolution H f U v) {c : ℝ} (hc : ∀ x ∈ frontier U, w x - v x ≤ c) :
    ∀ x ∈ closure U, w x - v x ≤ c := by
  suffices hU' : ∀ x ∈ U, w x - v x ≤ c by
    intro x hx
    by_cases hxU : x ∈ U
    · exact hU' x hxU
    · exact hc x ⟨hx, by rwa [hU.interior_eq]⟩
  intro x₀ hx₀
  by_contra hlt
  push Not at hlt
  set K := closure U with hKdef
  have hK : IsCompact K := hUb.isCompact_closure
  have hx₀K : x₀ ∈ K := subset_closure hx₀
  have hKne : K.Nonempty := ⟨x₀, hx₀K⟩
  obtain ⟨xw, -, hxw⟩ := hw.exists_isMaxOn hKne hK
  obtain ⟨xv, -, hxv⟩ := hv.exists_isMinOn hKne hK
  set a := w x₀ - v x₀ with ha
  set B := w xw - v xv - a with hB
  let Φ : ℕ → Plane × Plane → ℝ := fun n z => w z.1 - v z.2 - (n : ℝ) / 2 * ‖z.1 - z.2‖ ^ 2
  have hΦ : ∀ n, UpperSemicontinuousOn (Φ n) (K ×ˢ K) := fun n =>
    upperSemicontinuousOn_doubling hw hv (q := fun z => (n : ℝ) / 2 * ‖z.1 - z.2‖ ^ 2) (by fun_prop)
  choose z hzK hzmax using fun n => (hΦ n).exists_isMaxOn (hKne.prod hKne) (hK.prod hK)
  have hzmax' : ∀ n, ∀ x ∈ K, ∀ y ∈ K, Φ n (x, y) ≤ Φ n (z n) := fun n x hx y hy =>
    isMaxOn_iff.1 (hzmax n) (x, y) ⟨hx, hy⟩
  have hzΦ : ∀ n : ℕ, a ≤ Φ n (z n) := fun n => by
    have h := hzmax' n x₀ hx₀K x₀ hx₀K
    simpa [Φ, ha] using h
  have hΦle : ∀ n : ℕ, Φ n (z n) ≤ w (z n).1 - v (z n).2 := fun n => by
    have : 0 ≤ (n : ℝ) / 2 * ‖(z n).1 - (z n).2‖ ^ 2 := by positivity
    simp only [Φ]; linarith
  have hquad : ∀ n : ℕ, (n : ℝ) * ‖(z n).1 - (z n).2‖ ^ 2 ≤ 2 * B := fun n => by
    have h1 := hzΦ n
    have h2 : w (z n).1 ≤ w xw := isMaxOn_iff.1 hxw _ (hzK n).1
    have h3 : v xv ≤ v (z n).2 := isMinOn_iff.1 hxv _ (hzK n).2
    simp only [Φ] at h1
    linarith
  obtain ⟨zh, hzhK, σ, hσ, hlim⟩ := (hK.prod hK).tendsto_subseq hzK
  have hx_lim : Tendsto (fun k => (z (σ k)).1) atTop (𝓝 zh.1) := (continuous_fst.tendsto _).comp hlim
  have hy_lim : Tendsto (fun k => (z (σ k)).2) atTop (𝓝 zh.2) := (continuous_snd.tendsto _).comp hlim
  -- the limit point lies on the diagonal
  have hdiag : zh.2 = zh.1 := by
    have hd : Tendsto (fun k => ‖(z (σ k)).1 - (z (σ k)).2‖ ^ 2) atTop (𝓝 (‖zh.1 - zh.2‖ ^ 2)) :=
      ((hx_lim.sub hy_lim).norm).pow 2
    have hbound : ∀ k ≥ 1, ‖(z (σ k)).1 - (z (σ k)).2‖ ^ 2 ≤ 2 * B / k := fun k hk => by
      have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
      have hσk : (k : ℝ) ≤ σ k := by exact_mod_cast hσ.id_le k
      rw [le_div_iff₀ (by linarith)]
      have := hquad (σ k)
      nlinarith [sq_nonneg ‖(z (σ k)).1 - (z (σ k)).2‖]
    have hle : ‖zh.1 - zh.2‖ ^ 2 ≤ 0 :=
      le_of_tendsto_of_tendsto hd (tendsto_const_div_atTop_nhds_zero_nat (2 * B))
        (eventually_atTop.2 ⟨1, hbound⟩)
    have h0 : ‖zh.1 - zh.2‖ ^ 2 = 0 := le_antisymm hle (by positivity)
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, pow_eq_zero_iff, norm_eq_zero,
      sub_eq_zero] at h0
    exact h0.symm
  rw [hdiag] at hy_lim
  set xh := zh.1 with hxh
  have hxhK : xh ∈ K := hzhK.1
  have hx_limK : Tendsto (fun k => (z (σ k)).1) atTop (𝓝[K] xh) :=
    tendsto_nhdsWithin_iff.2 ⟨hx_lim, Eventually.of_forall fun k => (hzK (σ k)).1⟩
  have hy_limK : Tendsto (fun k => (z (σ k)).2) atTop (𝓝[K] xh) :=
    tendsto_nhdsWithin_iff.2 ⟨hy_lim, Eventually.of_forall fun k => (hzK (σ k)).2⟩
  -- the limit point is a maximum point of `w - v`, at least `a`
  have haxh : a ≤ w xh - v xh := by
    by_contra h
    push Not at h
    set δ := (a - (w xh - v xh)) / 2 with hδ
    have h1 : ∀ᶠ k in atTop, w (z (σ k)).1 < w xh + δ :=
      hx_limK.eventually (hw xh hxhK _ (by linarith))
    have h2 : ∀ᶠ k in atTop, v xh - δ < v (z (σ k)).2 :=
      hy_limK.eventually (hv xh hxhK _ (by linarith))
    obtain ⟨k, hk1, hk2⟩ := (h1.and h2).exists
    have := (hzΦ (σ k)).trans (hΦle (σ k))
    linarith
  have hxhU : xh ∈ U := by
    by_contra hxhU
    have := hc xh ⟨hxhK, by rwa [hU.interior_eq]⟩
    linarith
  -- the viscosity tests at the maximum points, for `k` large
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hU xh hxhU
  have hsub_ball : ∀ p ∈ ball xh (ε / 2), closedBall p (ε / 2) ⊆ K := fun p hp =>
    ((closedBall_subset_ball' (by rw [mem_ball] at hp; linarith)).trans hball).trans subset_closure
  have hfg : ∀ᶠ k in atTop, f (z (σ k)).2 ≤ g (z (σ k)).1 := by
    filter_upwards [hx_lim (ball_mem_nhds _ (half_pos hε)), hy_lim (ball_mem_nhds _ (half_pos hε))]
      with k hxk hyk
    exact le_of_isMaxOn_doubling hsub hsup (hball (ball_subset_ball (half_le_self hε.le) hxk))
      (hball (ball_subset_ball (half_le_self hε.le) hyk)) (half_pos hε) (hsub_ball _ hxk) (hsub_ball _ hyk)
      (fun x hx y hy => hzmax' (σ k) x hx y hy)
  have hfxh := ((hf.continuousAt (hU.mem_nhds hxhU)).tendsto).comp hy_lim
  have hgxh := ((hg.continuousAt (hU.mem_nhds hxhU)).tendsto).comp hx_lim
  have := le_of_tendsto_of_tendsto hfxh hgxh hfg
  exact (hgf xh hxhU).not_ge this

end ParetoPeeling
