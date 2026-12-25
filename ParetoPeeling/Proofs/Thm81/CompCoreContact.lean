import ParetoPeeling.Proofs.Thm81.CompCoreAlgebra
import ParetoPeeling.Proofs.Thm81.CompCoreTransfer
import ParetoPeeling.Proofs.Thm81.ComparisonInfConv

/-! # Theorem 8.1 comparison core: the contact at a doubled maximum

Let `b ∈ S_U` and `bε = generalInfConvolution b ε`. Suppose `(x, y)` maximizes
`a x' - l * bε y' - ‖x' - y'‖ ^ 2 / (2 θ)`, and the infimum at `y` is attained at `y - s` with
`y - s ∈ U`. Put `G = (θ l)⁻¹ • (x - y)`, the gradient of the lower test of `bε` at `y`
(paper proof of the comparison, "Db_ε(y) = p/λ"). Then:
* `1 ≤ H G` (the lower test transfers to `b` at the minimizing point `y - s ∈ U`);
* `bε (y + h) ≤ bε y + ⟪G, h⟫ + C ‖h‖²` and `bε y + ⟪G, h⟫ - C ‖h‖² ≤ bε (y + h)` for all `h`,
  with `C = (2ε)⁻¹ + (2θl)⁻¹`. The upper support `b (y - s) + ‖· - (y - s)‖² / (2ε)` and the
  lower test have a common gradient, which is `G = ε⁻¹ • s` by `compCore_eq_of_sandwich`. -/

open Set
open scoped InnerProductSpace

namespace ParetoPeeling.HigherDim

variable {d : ℕ}

theorem compCore_contact {H : Space d → ℝ} {U : Set (Space d)} {b : Space d → ℝ}
    (hb : IsPeelingSupersolution H U b) {ε θ l : ℝ} (hε : 0 < ε) (hθ : 0 < θ) (hl : 0 < l)
    {a : Space d → ℝ} {x y s : Space d}
    (hmax : ∀ x' y' : Space d,
      a x' - l * generalInfConvolution b ε y' - ‖x' - y'‖ ^ 2 / (2 * θ) ≤
        a x - l * generalInfConvolution b ε y - ‖x - y‖ ^ 2 / (2 * θ))
    (hs : generalInfConvolution b ε y = b (y - s) + ‖s‖ ^ 2 / (2 * ε))
    (hz : y - s ∈ U) :
    1 ≤ H ((θ * l)⁻¹ • (x - y)) ∧
      (∀ h : Space d, generalInfConvolution b ε (y + h) ≤
        generalInfConvolution b ε y + ⟪(θ * l)⁻¹ • (x - y), h⟫_ℝ +
          ((2 * ε)⁻¹ + (2 * θ * l)⁻¹) * ‖h‖ ^ 2) ∧
      (∀ h : Space d, generalInfConvolution b ε y + ⟪(θ * l)⁻¹ • (x - y), h⟫_ℝ -
          ((2 * ε)⁻¹ + (2 * θ * l)⁻¹) * ‖h‖ ^ 2 ≤ generalInfConvolution b ε (y + h)) := by
  have hb0 : ∀ x, 0 ≤ b x := hb.2.1
  have hlsc : LowerSemicontinuous b := hb.2.2.1
  have hθ' : θ ≠ 0 := hθ.ne'
  have hl' : l ≠ 0 := hl.ne'
  have hε' : ε ≠ 0 := hε.ne'
  -- Lower test at `y`, displacement form: `bε η ≥ bε y + (2θl)⁻¹ (‖x - y‖² - ‖η - x‖²)`.
  have hlowT : ∀ η : Space d, generalInfConvolution b ε y +
      (2 * θ * l)⁻¹ * (‖x - y‖ ^ 2 - ‖η - x‖ ^ 2) ≤ generalInfConvolution b ε η := by
    intro η
    have h1 := hmax x η
    rw [norm_sub_rev x η] at h1
    have hkey : (‖x - y‖ ^ 2 - ‖η - x‖ ^ 2) / (2 * θ) ≤
        l * (generalInfConvolution b ε η - generalInfConvolution b ε y) := by
      rw [sub_div]
      linarith [h1]
    have h3 : (2 * θ * l)⁻¹ * (‖x - y‖ ^ 2 - ‖η - x‖ ^ 2) =
        l⁻¹ * ((‖x - y‖ ^ 2 - ‖η - x‖ ^ 2) / (2 * θ)) := by
      ring
    have h4 := mul_le_mul_of_nonneg_left hkey (inv_nonneg.2 hl.le)
    rw [inv_mul_cancel_left₀ hl'] at h4
    rw [h3]
    linarith
  -- Upper support at `y` from the minimizing displacement `s`.
  have hupT : ∀ h : Space d, generalInfConvolution b ε (y + h) ≤
      generalInfConvolution b ε y + ε⁻¹ * ⟪s, h⟫_ℝ + (2 * ε)⁻¹ * ‖h‖ ^ 2 := by
    intro h
    have hc := generalInfConvolution_le_competitor hb0 hε (y + h) (s + h)
    have e1 : y + h - (s + h) = y - s := by abel
    rw [e1] at hc
    have e2 : ‖s + h‖ ^ 2 = ‖s‖ ^ 2 + 2 * ⟪s, h⟫_ℝ + ‖h‖ ^ 2 := norm_add_sq_real s h
    have e3 : ‖s + h‖ ^ 2 / (2 * ε) =
        ‖s‖ ^ 2 / (2 * ε) + ε⁻¹ * ⟪s, h⟫_ℝ + (2 * ε)⁻¹ * ‖h‖ ^ 2 := by
      rw [e2]
      field_simp
    rw [e3] at hc
    linarith
  -- Squeeze: the lower test and the upper support have the same gradient.
  have hGG : (θ * l)⁻¹ • (x - y) = ε⁻¹ • s := by
    refine compCore_eq_of_sandwich (α := (2 * θ * l)⁻¹) (β := (2 * ε)⁻¹) ?_ ?_
    · positivity
    · intro h'
      have hup' := hupT h'
      have hlo' := hlowT (y + h')
      have e4 : ‖y + h' - x‖ ^ 2 = ‖x - y‖ ^ 2 - 2 * ⟪x - y, h'⟫_ℝ + ‖h'‖ ^ 2 := by
        have e : y + h' - x = -(x - y) + h' := by abel
        rw [e, norm_add_sq_real, norm_neg, inner_neg_left]
        ring
      rw [e4] at hlo'
      have e6 : (2 * θ * l)⁻¹ * (‖x - y‖ ^ 2 - (‖x - y‖ ^ 2 - 2 * ⟪x - y, h'⟫_ℝ + ‖h'‖ ^ 2)) =
          (θ * l)⁻¹ * ⟪x - y, h'⟫_ℝ - (2 * θ * l)⁻¹ * ‖h'‖ ^ 2 := by
        ring
      have hN : 0 ≤ (2 * ε)⁻¹ * ‖h'‖ ^ 2 := by positivity
      simp only [real_inner_smul_left]
      linarith
  -- Transfer of the lower test to `b` at `y - s ∈ U`.
  have hle : ∀ w : Space d, (generalInfConvolution b ε y + (2 * θ * l)⁻¹ * ‖x - y‖ ^ 2 -
      ‖s‖ ^ 2 / (2 * ε)) + -(2 * θ * l)⁻¹ * ‖w - (x - s)‖ ^ 2 ≤ b w := by
    intro w
    have h1 := hlowT (w + s)
    have h2 := generalInfConvolution_le_competitor hb0 hε (w + s) s
    rw [add_sub_cancel_right] at h2
    have e : w + s - x = w - (x - s) := by abel
    rw [e] at h1
    linarith
  have heq : (generalInfConvolution b ε y + (2 * θ * l)⁻¹ * ‖x - y‖ ^ 2 -
      ‖s‖ ^ 2 / (2 * ε)) + -(2 * θ * l)⁻¹ * ‖(y - s) - (x - s)‖ ^ 2 = b (y - s) := by
    have e : (y - s) - (x - s) = -(x - y) := by abel
    rw [e, norm_neg, hs]
    ring
  have hk : (2 * -(2 * θ * l)⁻¹) • ((y - s) - (x - s)) = (θ * l)⁻¹ • (x - y) := by
    rw [show (y - s) - (x - s) = -(x - y) by abel]
    module
  have hH1 : 1 ≤ H ((θ * l)⁻¹ • (x - y)) := by
    have := compCore_transfer_quadratic hb hz hle heq
    rwa [hk] at this
  refine ⟨hH1, ?_, ?_⟩
  · intro h
    have hup' := hupT h
    rw [hGG]
    simp only [real_inner_smul_left]
    have hN : 0 ≤ (2 * θ * l)⁻¹ * ‖h‖ ^ 2 := by positivity
    linarith
  · intro h
    have hlo' := hlowT (y + h)
    have e4 : ‖y + h - x‖ ^ 2 = ‖x - y‖ ^ 2 - 2 * ⟪x - y, h⟫_ℝ + ‖h‖ ^ 2 := by
      have e : y + h - x = -(x - y) + h := by abel
      rw [e, norm_add_sq_real, norm_neg, inner_neg_left]
      ring
    rw [e4] at hlo'
    have e6 : (2 * θ * l)⁻¹ * (‖x - y‖ ^ 2 - (‖x - y‖ ^ 2 - 2 * ⟪x - y, h⟫_ℝ + ‖h‖ ^ 2)) =
        (θ * l)⁻¹ * ⟪x - y, h⟫_ℝ - (2 * θ * l)⁻¹ * ‖h‖ ^ 2 := by
      ring
    have hN : 0 ≤ (2 * ε)⁻¹ * ‖h‖ ^ 2 := by positivity
    simp only [real_inner_smul_left]
    linarith

end ParetoPeeling.HigherDim
