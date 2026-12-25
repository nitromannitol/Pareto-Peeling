import ParetoPeeling.Defs.HigherDim

/-! # Theorem 8.1 comparison core: quadratic test functions, a squeeze lemma, closed cones

Helper facts for `Proofs/Thm81/CompCore.lean` (the comparison with
every efficient-level supersolution):
* `compCore_quadratic_hasGradientAt`, `compCore_quadratic_gradient`: the gradient of
  `w ↦ A + k * ‖w - c‖ ^ 2` is `(2 * k) • (x - c)`;
* `compCore_quadratic_isSmoothTestFunctionAt`: such a function is a smooth test function;
* `compCore_eq_of_sandwich`: two-sided quadratic bounds with gradients `G`, `G'` force `G = G'`
  (this identifies the derivative of the inf-convolution);
* `compCore_linfCone_isClosed`: the signed cones `linfCone k s` are closed. -/

open Set Filter
open scoped InnerProductSpace ContDiff

namespace ParetoPeeling.HigherDim

variable {d : ℕ}

/-- The gradient of `w ↦ A + k * ‖w - c‖ ^ 2` at `x` is `(2 * k) • (x - c)`. -/
theorem compCore_quadratic_hasGradientAt (A k : ℝ) (c x : Space d) :
    HasGradientAt (fun w : Space d => A + k * ‖w - c‖ ^ 2) ((2 * k) • (x - c)) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hsub : HasFDerivAt (fun w : Space d => w - c) (ContinuousLinearMap.id ℝ (Space d)) x :=
    (hasFDerivAt_id x).sub_const c
  refine (((hsub.norm_sq).const_mul k).const_add A).congr_fderiv ?_
  ext v
  simp [InnerProductSpace.toDual_apply_apply]
  ring

theorem compCore_quadratic_gradient (A k : ℝ) (c x : Space d) :
    gradient (fun w : Space d => A + k * ‖w - c‖ ^ 2) x = (2 * k) • (x - c) :=
  (compCore_quadratic_hasGradientAt A k c x).gradient

theorem compCore_quadratic_contDiff (A k : ℝ) (c : Space d) :
    ContDiff ℝ ∞ (fun w : Space d => A + k * ‖w - c‖ ^ 2) :=
  contDiff_const.add (contDiff_const.mul ((contDiff_id.sub contDiff_const).norm_sq ℝ))

theorem compCore_quadratic_isSmoothTestFunctionAt (A k : ℝ) (c x : Space d) :
    IsSmoothTestFunctionAt (fun w : Space d => A + k * ‖w - c‖ ^ 2) x :=
  ⟨univ, Filter.univ_mem, (compCore_quadratic_contDiff A k c).contDiffOn⟩

/-- Two-sided quadratic bounds `⟪G, h⟫ - α‖h‖² ≤ ⟪G', h⟫ + β‖h‖²` for all `h`, with `α + β > 0`,
force `G = G'`: test `h = t • (G - G')` with `t = 1 / (2 (α + β))`. -/
theorem compCore_eq_of_sandwich {G G' : Space d} {α β : ℝ} (hsum : 0 < α + β)
    (h : ∀ h : Space d, ⟪G, h⟫_ℝ - α * ‖h‖ ^ 2 ≤ ⟪G', h⟫_ℝ + β * ‖h‖ ^ 2) : G = G' := by
  obtain ⟨v, hv⟩ : ∃ v : Space d, v = G - G' := ⟨_, rfl⟩
  obtain ⟨σ, hσ⟩ : ∃ σ : ℝ, σ = α + β := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = 1 / (2 * σ) := ⟨_, rfl⟩
  have hσpos : 0 < σ := by rw [hσ]; exact hsum
  have htpos : 0 < t := by rw [ht]; positivity
  have htσ : t * σ = 1 / 2 := by rw [ht]; field_simp
  have hkey := h (t • v)
  have hGv : ⟪G, v⟫_ℝ - ⟪G', v⟫_ℝ = ‖v‖ ^ 2 := by
    rw [← inner_sub_left, ← hv, real_inner_self_eq_norm_sq]
  rw [real_inner_smul_right, real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs,
    sq_abs] at hkey
  -- `hkey : t * ⟪G, v⟫ - α * (t ^ 2 * ‖v‖ ^ 2) ≤ t * ⟪G', v⟫ + β * (t ^ 2 * ‖v‖ ^ 2)`
  have h1 : t * ‖v‖ ^ 2 ≤ σ * (t ^ 2 * ‖v‖ ^ 2) := by
    have e : t * ‖v‖ ^ 2 = t * ⟪G, v⟫_ℝ - t * ⟪G', v⟫_ℝ := by rw [← hGv]; ring
    rw [hσ]
    nlinarith [hkey, e]
  have h2 : σ * (t ^ 2 * ‖v‖ ^ 2) = t * ‖v‖ ^ 2 / 2 := by
    calc σ * (t ^ 2 * ‖v‖ ^ 2) = (t * σ) * (t * ‖v‖ ^ 2) := by ring
      _ = t * ‖v‖ ^ 2 / 2 := by rw [htσ]; ring
  have hN : ‖v‖ ^ 2 ≤ 0 := by
    have h3 : t * ‖v‖ ^ 2 ≤ 0 := by linarith
    by_contra hcon
    have : 0 < t * ‖v‖ ^ 2 := mul_pos htpos (not_le.mp hcon)
    linarith
  have hv0 : ‖v‖ = 0 := by nlinarith [norm_nonneg v]
  have hv' : v = 0 := norm_eq_zero.1 hv0
  rw [hv, sub_eq_zero] at hv'
  exact hv'

/-- Signed cones are closed: `linfCone k s = {x | signedCoord x = linfNorm x}`. -/
theorem compCore_linfCone_isClosed (k : Fin d) (s : Bool) : IsClosed (linfCone k s) := by
  have hc : Continuous fun x : Space d => if s then x k else -x k := by
    cases s <;> simp <;> fun_prop
  have hn : Continuous fun x : Space d => linfNorm x := by
    unfold linfNorm
    fun_prop
  exact isClosed_eq hc hn

end ParetoPeeling.HigherDim
