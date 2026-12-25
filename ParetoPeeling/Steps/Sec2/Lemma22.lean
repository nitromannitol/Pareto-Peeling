import ParetoPeeling.Statements.Section2
import ParetoPeeling.Infra.NormGeometry

/-! # Steps of the proof of Lemma 2.2 (`lemma:local-boundedness`)

The proof of Lemma 2.2 is split into three steps about a pair
`(w, v)` of unit vectors with `w × v > 0` (the basis of eq. `eq:normball-facets`, which exists for every `p ∈ 𝒩*`
by `PlanarNorm.isFlatConeBasis_flatW_flatV`):

* `Lemma22GramStep`: the rotation `w = (cos θ, sin θ)`, `v = (-cos θ, sin θ)` and the polar form of
  `ξ` express `‖ξ‖²` through `⟨ξ, w⟩`, `⟨ξ, v⟩`; written without coordinates, this is the Gram identity
  `‖ξ‖² (w × v)² = ⟨ξ, w⟩² - 2⟨w, v⟩⟨ξ, w⟩⟨ξ, v⟩ + ⟨ξ, v⟩²`;
* `Lemma22TanStep` (last equality): with the angle `θ₀ = (π - arccos⟨w, v⟩)/2` produced by the
  rotation (`⟨w, v⟩ = -cos 2θ₀`, `w × v = sin 2θ₀`), `tan θ₀ = (1 + ⟨w, v⟩)/(w × v)`;
* `Lemma22AngleStep`: `θ₀ ≤ θ = (π - arcsin(w × v))/2`, the angle of the
  printed statement.

The maximization in `ψ` becomes `2 ⟨ξ, w⟩⟨ξ, v⟩ ≤ ⟨ξ, w⟩² + ⟨ξ, v⟩²` and is done inside
`lemma22Corrected_of_steps`; the support claim with `θ₀` (`Lemma22LocalBoundednessCorrectedStmt`) follows from the first
two steps, and the printed statement (`Lemma22LocalBoundednessStmt`) from it and the third one, since `tan` is
increasing on `(-π/2, π/2)`.
-/

open scoped InnerProductSpace

namespace ParetoPeeling

/-- **Step of Lemma 2.2** (the rotation and the polar form of `ξ`),
coordinate-free: for unit vectors `w, v`,
`‖ξ‖² (w × v)² = ⟨ξ, w⟩² - 2⟨w, v⟩⟨ξ, w⟩⟨ξ, v⟩ + ⟨ξ, v⟩²`. -/
def Lemma22GramStep : Prop :=
  ∀ w v ξ : Plane, ‖w‖ = 1 → ‖v‖ = 1 →
    ‖ξ‖ ^ 2 * cross w v ^ 2 = ⟪ξ, w⟫_ℝ ^ 2 - 2 * ⟪w, v⟫_ℝ * ⟪ξ, w⟫_ℝ * ⟪ξ, v⟫_ℝ + ⟪ξ, v⟫_ℝ ^ 2

/-- **Step of Lemma 2.2** (the final equality
`cos²(π/2 - θ)/sin(π - 2θ) = tan θ / 2`), for the angle `θ₀ = (π - arccos⟨w, v⟩)/2` of the rotation: for unit
vectors `w, v` with `w × v > 0`, `tan θ₀ = (1 + ⟨w, v⟩)/(w × v)`. -/
def Lemma22TanStep : Prop :=
  ∀ w v : Plane, ‖w‖ = 1 → ‖v‖ = 1 → 0 < cross w v →
    Real.tan ((Real.pi - Real.arccos ⟪w, v⟫_ℝ) / 2) = (1 + ⟪w, v⟫_ℝ) / cross w v

/-- **Step of Lemma 2.2** (with the angle that the proof of Proposition 2.5 needs):
for unit vectors `w, v` with `w × v > 0`, `θ₀ = (π - arccos⟨w, v⟩)/2 ≤ θ = (π - arcsin(w × v))/2`. -/
def Lemma22AngleStep : Prop :=
  ∀ w v : Plane, ‖w‖ = 1 → ‖v‖ = 1 → 0 < cross w v →
    (Real.pi - Real.arccos ⟪w, v⟫_ℝ) / 2 ≤ (Real.pi - Real.arcsin (cross w v)) / 2

/-- The support claim of Lemma 2.2 with the angle `θ₀` (`Lemma22LocalBoundednessCorrectedStmt`) from the Gram step
and the tangent step. The bound holds for every `ξ ∈ ℝ²`, not only for `ξ ∈ Q_p^*`. -/
theorem lemma22Corrected_of_steps (hG : Lemma22GramStep) (hT : Lemma22TanStep) :
    Lemma22LocalBoundednessCorrectedStmt := by
  intro φ p hp ξ _
  obtain ⟨hw, hv, hs, -⟩ := PlanarNorm.isFlatConeBasis_flatW_flatV hp
  set w := φ.flatW p
  set v := φ.flatV p
  have habs : |cross v w| = cross w v := by rw [cross_comm, abs_neg, abs_of_pos hs]
  rw [habs, hT w v hw hv hs]
  have hgram := hG w v ξ hw hv
  have hww := hG w v w hw hv
  rw [real_inner_self_eq_norm_sq, hw] at hww
  -- `hww : (w × v)² = 1 - ⟨w, v⟩²`
  set c := ⟪w, v⟫_ℝ
  set s := cross w v
  set x := ⟪ξ, w⟫_ℝ
  set y := ⟪ξ, v⟫_ℝ
  have hc : 0 ≤ 1 + c := by nlinarith [sq_nonneg s, sq_nonneg (1 + c), sq_nonneg (1 - c)]
  have key : 2 * x * y * s ^ 2 ≤ ‖ξ‖ ^ 2 * (1 + c) * s ^ 2 := by
    have h1 : ‖ξ‖ ^ 2 * (1 + c) * s ^ 2 - 2 * x * y * s ^ 2 = (1 + c) * (x - y) ^ 2 := by
      have hs2 : s ^ 2 = (1 - c) * (1 + c) := by nlinarith [hww]
      calc ‖ξ‖ ^ 2 * (1 + c) * s ^ 2 - 2 * x * y * s ^ 2
          = (1 + c) * (‖ξ‖ ^ 2 * s ^ 2) - 2 * x * y * s ^ 2 := by ring
        _ = (1 + c) * (x - y) ^ 2 := by rw [hgram, hs2]; ring
    nlinarith [mul_nonneg hc (sq_nonneg (x - y))]
  have key' : 2 * x * y ≤ ‖ξ‖ ^ 2 * (1 + c) := le_of_mul_le_mul_right key (by positivity)
  have : ‖ξ‖ ^ 2 * ((1 + c) / s) / 2 = (‖ξ‖ ^ 2 * (1 + c) / 2) / s := by ring
  rw [this, div_le_div_iff_of_pos_right hs]
  linarith

/-- **Lemma 2.2** as printed (`Lemma22LocalBoundednessStmt`) from the three steps: the support claim with `θ₀`, then
`θ₀ ≤ θ` and the monotonicity of `tan` on `(-π/2, π/2)`. -/
theorem lemma22_of_steps (hG : Lemma22GramStep) (hT : Lemma22TanStep) (hA : Lemma22AngleStep) :
    Lemma22LocalBoundednessStmt := by
  intro φ p hp ξ hξ
  refine (lemma22Corrected_of_steps hG hT φ p hp ξ hξ).trans ?_
  obtain ⟨hw, hv, hs, -⟩ := PlanarNorm.isFlatConeBasis_flatW_flatV hp
  have hθ := hA _ _ hw hv hs
  have h0 : -(Real.pi / 2) < (Real.pi - Real.arccos ⟪φ.flatW p, φ.flatV p⟫_ℝ) / 2 := by
    linarith [Real.arccos_le_pi ⟪φ.flatW p, φ.flatV p⟫_ℝ, Real.pi_pos]
  have h1 : (Real.pi - Real.arcsin (cross (φ.flatW p) (φ.flatV p))) / 2 < Real.pi / 2 := by
    linarith [Real.arcsin_pos.2 hs]
  have htan := Real.strictMonoOn_tan.monotoneOn ⟨h0, hθ.trans_lt h1⟩ ⟨h0.trans_le hθ, h1⟩ hθ
  have := sq_nonneg ‖ξ‖
  gcongr
