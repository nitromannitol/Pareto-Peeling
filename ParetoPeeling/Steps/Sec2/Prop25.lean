import ParetoPeeling.Statements.Section2
import ParetoPeeling.Infra.NormGeometry

/-! # Steps of the proof of Proposition 2.5 (`prop:hj-finite-set`)

The proof of Proposition 2.5 is split into two steps, and the
reduction `prop25_of_steps` also uses Lemma 2.2 in the form with the angle `θ₀(p) = (π - arccos⟨w_p, v_p⟩)/2`
(`Lemma22LocalBoundednessCorrectedStmt`, corrected; proved in
`ParetoPeeling.Proofs.Sec2.LocalBoundedness`):

* `Prop25WideFiniteStep` (eq. `eq:finite-set`): for each `δ > 0` the set `𝒩*(δ)` of corners whose
  facet cone `𝒬_p` contains two unit vectors `v, w` with `|v × w| > δ` is finite;
* `Prop25TanToWideStep` ("this readily implies `p ∈ 𝒩*(δ)`"): a lower bound `tan θ₀(p) ≥ K > 0`
  forces `p ∈ 𝒩*(δ)` for some `δ > 0` depending only on `K`.

**Reported issues.**
* Eq. `eq:finite-set` defines `𝒩*(δ)` by "`|v × w| > δ` for some `v, w ∈ 𝒬_p`", with no normalization of
  `v, w`. Since `𝒬_p` is a cone with nonempty interior for `p ∈ 𝒩*` (`PlanarNorm.interior_facetCone_nonempty`),
  scaling gives `𝒩*(δ) = 𝒩*` for every `δ`, and the claim "`𝒩*(δ)` is finite" is false whenever `𝒩*` is infinite.
  Here `v, w` are unit vectors (`PlanarNorm.wideCornerSet`); with this normalization both claims hold.
* In the printed text: "`{φ* ≤ 1}` has finite perimeter" and "the segments `𝒬_p ∩ {φ* = 1}`" should read `{φ ≤ 1}` and
  `𝒬_p ∩ {φ = 1}` (`𝒬_p` lies in the primal space; its intersection with `{φ = 1}` is a facet of the unit ball).
* In the printed text: "where `tan(θ(p)) = (π - arcsin(w_p × v_p))/2`" should read
  "where `θ(p) = (π - arccos⟨w_p, v_p⟩)/2`": with the printed angle, `tan θ(p) = (1 + |⟨w_p, v_p⟩|)/(w_p × v_p)` is
  large for the narrow cones with `⟨w_p, v_p⟩ → -1`, so `tan θ(p) ≥ 2M/R²` does not give `p ∈ 𝒩*(δ)`.
-/

open scoped InnerProductSpace

namespace ParetoPeeling

namespace PlanarNorm

variable (φ : PlanarNorm)

/-- The set `𝒩*(δ) = {p ∈ 𝒩* | |v × w| > δ for some unit vectors v, w ∈ 𝒬_p}` (eq. `eq:finite-set`).
The printed definition has no normalization of `v, w`, which makes it
equal to `𝒩*` (see the module docstring); `v, w` are taken of Euclidean norm one. -/
def wideCornerSet (δ : ℝ) : Set Plane :=
  {p ∈ φ.cornerSet | ∃ v ∈ φ.facetCone p, ∃ w ∈ φ.facetCone p, ‖v‖ = 1 ∧ ‖w‖ = 1 ∧ δ < |cross v w|}

end PlanarNorm

/-- **Step of Proposition 2.5** (eq. `eq:finite-set`): for each
`δ > 0`, the set `𝒩*(δ)` (`PlanarNorm.wideCornerSet`) is finite. -/
def Prop25WideFiniteStep : Prop :=
  ∀ (φ : PlanarNorm) (δ : ℝ), 0 < δ → (φ.wideCornerSet δ).Finite

/-- **Step of Proposition 2.5** (with `θ₀` in place of the
printed angle): for each `K > 0`
there is `δ > 0` such that every `p ∈ 𝒩*` with `tan θ₀(p) ≥ K`, `θ₀(p) = (π - arccos⟨w_p, v_p⟩)/2`, lies in
`𝒩*(δ)`. -/
def Prop25TanToWideStep : Prop :=
  ∀ (φ : PlanarNorm) (K : ℝ), 0 < K → ∃ δ : ℝ, 0 < δ ∧ ∀ p ∈ φ.cornerSet,
    K ≤ Real.tan ((Real.pi - Real.arccos ⟪φ.flatW p, φ.flatV p⟫_ℝ) / 2) → p ∈ φ.wideCornerSet δ

namespace PlanarNorm

variable {φ : PlanarNorm}

/-- If `⟨ξ, w_p⟩ ≤ 0` and `⟨ξ, v_p⟩ ≤ 0` then `ξ ∈ Q_p^*` (for every `p`). -/
lemma mem_flatDualCone_of_inner_nonpos {p ξ : Plane} (hw : ⟪ξ, φ.flatW p⟫_ℝ ≤ 0)
    (hv : ⟪ξ, φ.flatV p⟫_ℝ ≤ 0) : ξ ∈ φ.flatDualCone p := by
  simp only [flatDualCone, Set.mem_iInter, Set.mem_setOf_eq]
  rintro x ⟨a, b, ha, hb, rfl⟩
  rw [inner_add_right, inner_smul_right, inner_smul_right]
  exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha hw) (mul_nonpos_of_nonneg_of_nonpos hb hv)

end PlanarNorm

/-- **Proposition 2.5** from its two steps and Lemma 2.2 with the angle `θ₀`: if `‖ξ‖ ≤ R` and
`|v_p × w_p|⁻¹⟨ξ, v_p⟩⟨ξ, w_p⟩ ≥ M`, then `ξ` or `-ξ` lies in `Q_p^*` (both inner products have the same sign), so
Lemma 2.2 gives `2M ≤ ‖ξ‖² tan θ₀(p) ≤ R² tan θ₀(p)`; hence `𝒩*_{R,M} ⊆ 𝒩*(δ)` for the `δ` attached to
`K = 2M/R²`. -/
theorem prop25_of_steps (hL : Lemma22LocalBoundednessCorrectedStmt) (hF : Prop25WideFiniteStep)
    (hW : Prop25TanToWideStep) : Prop25Stmt := by
  intro φ R M hR hM
  obtain ⟨δ, hδ, hδW⟩ := hW φ (2 * M / R ^ 2) (by positivity)
  refine (hF φ δ hδ).subset ?_
  rintro p ⟨hp, ξ, hξR, hξM⟩
  refine hδW p hp ?_
  set T := Real.tan ((Real.pi - Real.arccos ⟪φ.flatW p, φ.flatV p⟫_ℝ) / 2)
  set a := |cross (φ.flatV p) (φ.flatW p)|
  -- some `ζ ∈ {ξ, -ξ}` lies in `Q_p^*`, with the same value of the Hamiltonian term and the same norm
  obtain ⟨ζ, hζ, hζn, hζM⟩ : ∃ ζ ∈ φ.flatDualCone p, ‖ζ‖ = ‖ξ‖ ∧
      M ≤ ⟪ζ, φ.flatV p⟫_ℝ * ⟪ζ, φ.flatW p⟫_ℝ / a := by
    have hM' : M ≤ ⟪ξ, φ.flatV p⟫_ℝ * ⟪ξ, φ.flatW p⟫_ℝ / a := by
      rw [div_eq_inv_mul, ← mul_assoc]; exact hξM
    have ha : 0 ≤ a := abs_nonneg _
    have hprod : 0 < ⟪ξ, φ.flatV p⟫_ℝ * ⟪ξ, φ.flatW p⟫_ℝ := by
      by_contra h
      have : ⟪ξ, φ.flatV p⟫_ℝ * ⟪ξ, φ.flatW p⟫_ℝ / a ≤ 0 := div_nonpos_of_nonpos_of_nonneg (not_lt.mp h) ha
      linarith
    rcases pos_and_pos_or_neg_and_neg_of_mul_pos hprod with ⟨hv, hw⟩ | ⟨hv, hw⟩
    · refine ⟨-ξ, PlanarNorm.mem_flatDualCone_of_inner_nonpos ?_ ?_, norm_neg ξ, ?_⟩
      · rw [inner_neg_left]; linarith
      · rw [inner_neg_left]; linarith
      · rw [inner_neg_left, inner_neg_left, neg_mul_neg]; exact hM'
    · exact ⟨ξ, PlanarNorm.mem_flatDualCone_of_inner_nonpos hw.le hv.le, rfl, hM'⟩
  have hT := hL φ p hp ζ hζ
  have hξ2 : ‖ζ‖ ^ 2 ≤ R ^ 2 := by
    rw [hζn]; exact pow_le_pow_left₀ (norm_nonneg _) (mem_closedBall_zero_iff.mp hξR) 2
  have hTpos : 0 < T := by
    by_contra h
    have : ‖ζ‖ ^ 2 * T / 2 ≤ 0 := by
      have := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg ‖ζ‖) (not_lt.mp h); linarith
    linarith
  rw [div_le_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_right hξ2 hTpos.le]

end ParetoPeeling
