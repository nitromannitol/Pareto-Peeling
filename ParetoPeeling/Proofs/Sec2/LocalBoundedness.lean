import ParetoPeeling.Steps.Sec2.Lemma22
import ParetoPeeling.Steps.Sec2.Prop26
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! # Proof of Lemma 2.2 (`lemma:local-boundedness`) and of its support claim with the angle `θ₀`

The printed statement is proved as it stands. The bound with `θ₀(p) = (π - arccos⟨w_p, v_p⟩)/2` is a support
claim, used in the proof of Proposition 2.5.

The three steps of `ParetoPeeling.Steps.Sec2.Lemma22` are proved here:
* `lemma22GramStep` from the planar identity `norm_sq_mul_cross_sq` (in coordinates);
* `lemma22TanStep` from the half-angle formula `tan_pi_sub_div_two`:
  `tan((π - β)/2) = (1 + cos β)/sin β` for `0 < β < π`, applied to `β = arccos⟨w, v⟩`, whose sine is `w × v`
  by Lagrange's identity `cross_sq_add_inner_sq`;
* `lemma22AngleStep`: `arcsin(w × v) ≤ arccos⟨w, v⟩`, an equality when `⟨w, v⟩ ≥ 0`
  (`Real.arccos_eq_arcsin`), and `arcsin ≤ π/2 < arccos⟨w, v⟩` otherwise.

Main results: `lemma22LocalBoundednessCorrected : Lemma22LocalBoundednessCorrectedStmt` (the support claim with
`θ₀`) and `lemma22LocalBoundedness : Lemma22LocalBoundednessStmt` (Lemma 2.2 as printed). Both bounds hold for every
`ξ ∈ ℝ²`, not only for `ξ ∈ Q_p^*` (the maximization is `2xy ≤ x² + y²`).
For unit `w, v` with `w × v > 0`, `tan θ₀ = (1 + ⟨w, v⟩)/(w × v)` and `tan θ = (1 + |⟨w, v⟩|)/(w × v)`
(`tan_theta_eq`), so the two bounds agree iff `⟨w, v⟩ ≥ 0`.

The file also proves the steps of Propositions 2.5 and 2.6 (the subsection "Continuity of the Hamiltonian",
which starts from local boundedness):
* `prop25WideFiniteStep` (`𝒩*(δ)` finite, by packing disjoint balls `B((a + b)/4, δ/4) ⊆ int(𝒬_p)` of equal
  Lebesgue measure in `B(0, 1 + δ)`, in place of the perimeter argument);
* `prop25TanToWideStep` (`tan θ₀(p) ≥ K` forces `p ∈ 𝒩*(K/(2(K + 1)))`);
* `prop26LowerSemicontinuousStep`;
and assembles `prop25 : Prop25Stmt` (Proposition 2.5, fully proved) and
`prop26_of_prop23_prop24 : Prop23KeyDualityStmt → Prop24NoncoerciveStmt → Prop26ContinuityStmt`.
-/

open scoped InnerProductSpace

namespace ParetoPeeling

/-- The planar Gram identity `‖ξ‖² (w × v)² = ‖v‖²⟨ξ, w⟩² - 2⟨w, v⟩⟨ξ, w⟩⟨ξ, v⟩ + ‖w‖²⟨ξ, v⟩²`. -/
lemma norm_sq_mul_cross_sq (w v ξ : Plane) :
    ‖ξ‖ ^ 2 * cross w v ^ 2 =
      ‖v‖ ^ 2 * ⟪ξ, w⟫_ℝ ^ 2 - 2 * ⟪w, v⟫_ℝ * ⟪ξ, w⟫_ℝ * ⟪ξ, v⟫_ℝ + ‖w‖ ^ 2 * ⟪ξ, v⟫_ℝ ^ 2 := by
  simp only [norm_sq_eq_coord, inner_eq_coord, cross]; ring

/-- Lagrange's identity in the plane: `(w × v)² + ⟨w, v⟩² = ‖w‖² ‖v‖²`. -/
lemma cross_sq_add_inner_sq (w v : Plane) : cross w v ^ 2 + ⟪w, v⟫_ℝ ^ 2 = ‖w‖ ^ 2 * ‖v‖ ^ 2 := by
  simp only [norm_sq_eq_coord, inner_eq_coord, cross]; ring

/-- The half-angle formula `tan((π - β)/2) = (1 + cos β)/sin β` for `0 < β < π`. -/
lemma tan_pi_sub_div_two {β : ℝ} (h0 : 0 < β) (hπ : β < Real.pi) :
    Real.tan ((Real.pi - β) / 2) = (1 + Real.cos β) / Real.sin β := by
  obtain ⟨γ, rfl⟩ : ∃ γ, β = 2 * γ := ⟨β / 2, by ring⟩
  have hs : 0 < Real.sin γ := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hc : 0 < Real.cos γ := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  rw [show (Real.pi - 2 * γ) / 2 = Real.pi / 2 - γ by ring, Real.tan_pi_div_two_sub,
    Real.tan_eq_sin_div_cos, Real.cos_two_mul, Real.sin_two_mul]
  field_simp
  ring

/-- For unit vectors `w, v` with `w × v > 0`: `(w × v)² = 1 - ⟨w, v⟩²` and `|⟨w, v⟩| < 1`. -/
lemma cross_sq_eq_and_abs_inner_lt {w v : Plane} (hw : ‖w‖ = 1) (hv : ‖v‖ = 1) (hs : 0 < cross w v) :
    cross w v ^ 2 = 1 - ⟪w, v⟫_ℝ ^ 2 ∧ -1 < ⟪w, v⟫_ℝ ∧ ⟪w, v⟫_ℝ < 1 := by
  have h := cross_sq_add_inner_sq w v
  rw [hw, hv] at h
  have hlt : ⟪w, v⟫_ℝ ^ 2 < 1 := by nlinarith [pow_pos hs 2]
  have := abs_lt.mp (sq_lt_one_iff_abs_lt_one _ |>.mp hlt)
  exact ⟨by linarith, this⟩

theorem lemma22GramStep : Lemma22GramStep := by
  intro w v ξ hw hv
  rw [norm_sq_mul_cross_sq, hw, hv]; ring

theorem lemma22TanStep : Lemma22TanStep := by
  intro w v hw hv hs
  obtain ⟨hsq, hlo, hhi⟩ := cross_sq_eq_and_abs_inner_lt hw hv hs
  rw [tan_pi_sub_div_two (Real.arccos_pos.2 hhi) (Real.arccos_lt_pi.2 hlo),
    Real.cos_arccos hlo.le hhi.le, Real.sin_arccos, ← hsq, Real.sqrt_sq hs.le]

/-- `tan θ = (1 + |⟨w, v⟩|)/(w × v)` for the printed angle `θ = (π - arcsin(w × v))/2`,
for unit vectors `w, v` with `w × v > 0`. -/
lemma tan_theta_eq {w v : Plane} (hw : ‖w‖ = 1) (hv : ‖v‖ = 1) (hs : 0 < cross w v) :
    Real.tan ((Real.pi - Real.arcsin (cross w v)) / 2) = (1 + |⟪w, v⟫_ℝ|) / cross w v := by
  obtain ⟨hsq, hlo, hhi⟩ := cross_sq_eq_and_abs_inner_lt hw hv hs
  have hs1 : cross w v ≤ 1 := by nlinarith [sq_nonneg ⟪w, v⟫_ℝ]
  rw [tan_pi_sub_div_two (Real.arcsin_pos.2 hs)
      ((Real.arcsin_le_pi_div_two _).trans_lt (by linarith [Real.pi_pos])),
    Real.cos_arcsin, Real.sin_arcsin (by linarith) hs1, hsq, sub_sub_cancel, Real.sqrt_sq_eq_abs]

theorem lemma22AngleStep : Lemma22AngleStep := by
  intro w v hw hv hs
  obtain ⟨hsq, hlo, hhi⟩ := cross_sq_eq_and_abs_inner_lt hw hv hs
  suffices Real.arcsin (cross w v) ≤ Real.arccos ⟪w, v⟫_ℝ by linarith
  rcases le_or_gt 0 ⟪w, v⟫_ℝ with hc | hc
  · rw [Real.arccos_eq_arcsin hc, ← hsq, Real.sqrt_sq hs.le]
  · exact (Real.arcsin_le_pi_div_two _).trans (not_le.mp (mt Real.arccos_le_pi_div_two.mp (not_le.mpr hc))).le

/-- **Support claim for Lemma 2.2, with the angle `θ₀`**: for `p ∈ 𝒩*` and `ξ ∈ Q_p^*`,
`⟨ξ, v_p⟩⟨ξ, w_p⟩ / |v_p × w_p| ≤ ‖ξ‖² tan(θ₀(p)) / 2`, `θ₀(p) = (π - arccos⟨w_p, v_p⟩)/2`. -/
theorem lemma22LocalBoundednessCorrected : Lemma22LocalBoundednessCorrectedStmt :=
  lemma22Corrected_of_steps lemma22GramStep lemma22TanStep

/-- **Lemma 2.2** (`lemma:local-boundedness`), as printed. -/
theorem lemma22LocalBoundedness : Lemma22LocalBoundednessStmt :=
  lemma22_of_steps lemma22GramStep lemma22TanStep lemma22AngleStep

/-! ### Steps of Propositions 2.5 and 2.6 -/

lemma cross_perp_right (x y : Plane) : cross x (perp y) = ⟪x, y⟫_ℝ := by
  simp only [cross, inner_eq_coord, perp_zero_coord, perp_one_coord]; ring

lemma norm_perp (x : Plane) : ‖perp x‖ = ‖x‖ := by
  have h : ‖perp x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [norm_sq_eq_coord, norm_sq_eq_coord, perp_zero_coord, perp_one_coord]; ring
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h

lemma abs_cross_le (x y : Plane) : |cross x y| ≤ ‖x‖ * ‖y‖ :=
  abs_le_of_sq_le_sq (by rw [mul_pow, ← cross_sq_add_inner_sq]; nlinarith [sq_nonneg ⟪x, y⟫_ℝ])
    (by positivity)

lemma cross_sub_right (a x y : Plane) : cross a (x - y) = cross a x - cross a y := by
  simp [cross]; ring

namespace PlanarNorm

variable {φ : PlanarNorm}

/-- For `p ∈ 𝒩*` and `v, w ∈ 𝒬_p` with `v × w > 0`, the cone `{x | v × x ≥ 0, w × x ≤ 0}` spanned by `v, w` lies in
`𝒬_p`. -/
lemma mem_facetCone_of_cross {p v w x : Plane} (hp : p ∈ φ.cornerSet) (hv : v ∈ φ.facetCone p)
    (hw : w ∈ φ.facetCone p) (hvw : 0 < cross v w) (h1 : 0 ≤ cross v x) (h2 : cross w x ≤ 0) :
    x ∈ φ.facetCone p := by
  have hx : cross v w • x = (-cross w x) • v + cross v x • w := by
    rw [cross_smul_eq, neg_smul, sub_eq_add_neg, add_comm]
  have : x = (cross v w)⁻¹ • ((-cross w x) • v + cross v x • w) := by
    rw [← hx, smul_smul, inv_mul_cancel₀ hvw.ne', one_smul]
  rw [this]
  exact smul_mem_facetCone (inv_nonneg.2 hvw.le) (add_mem_facetCone hp.1.le
    (smul_mem_facetCone (by linarith) hv) (smul_mem_facetCone h1 hw))

end PlanarNorm

open MeasureTheory in
/-- **Step of Proposition 2.5** (eq. `eq:finite-set`): `𝒩*(δ)` is finite. Instead of the perimeter
argument of the paper: if `a, b ∈ 𝒬_p` are unit vectors with `a × b > δ`, the ball `B((a + b)/4, δ/4)` lies in
`int(𝒬_p) ∩ B(0, 1 + δ)`; these sets are pairwise disjoint (`PlanarNorm.disjoint_interior_facetCone`) in a set of
finite Lebesgue measure, so only finitely many of them have measure `≥ |B(0, δ/4)| > 0`. -/
theorem prop25WideFiniteStep : Prop25WideFiniteStep := by
  intro φ δ hδ
  set As : φ.cornerSet → Set Plane := fun p => interior (φ.facetCone p) ∩ Metric.ball 0 (1 + δ)
  set ε := volume (Metric.ball (0 : Plane) (δ / 4))
  have hε : 0 < ε := Metric.measure_ball_pos _ _ (by positivity)
  have hfin := Measure.finite_const_le_meas_of_disjoint_iUnion₀ volume hε (As := As)
    (fun _ => (isOpen_interior.inter Metric.isOpen_ball).measurableSet.nullMeasurableSet)
    (fun p q hpq => Disjoint.aedisjoint
      ((PlanarNorm.disjoint_interior_facetCone fun h => hpq (Subtype.ext h)).mono
        Set.inter_subset_left Set.inter_subset_left))
    (ne_top_of_le_ne_top measure_ball_lt_top.ne
      (measure_mono (Set.iUnion_subset fun _ => Set.inter_subset_right)))
  refine (hfin.image Subtype.val).subset ?_
  rintro p ⟨hp, v, hv, w, hw, hv1, hw1, hδvw⟩
  refine ⟨⟨p, hp⟩, ?_, rfl⟩
  obtain ⟨a, ha, b, hb, ha1, hb1, hab⟩ : ∃ a ∈ φ.facetCone p, ∃ b ∈ φ.facetCone p,
      ‖a‖ = 1 ∧ ‖b‖ = 1 ∧ δ < cross a b := by
    rcases lt_abs.1 hδvw with h | h
    · exact ⟨v, hv, w, hw, hv1, hw1, h⟩
    · exact ⟨w, hw, v, hv, hw1, hv1, by rw [cross_comm]; linarith⟩
  set z : Plane := (1 / 4 : ℝ) • (a + b)
  have hz1 : cross a z = cross a b / 4 := by simp [z, cross]; ring
  have hz2 : cross b z = -(cross a b / 4) := by simp [z, cross]; ring
  have hzn : ‖z‖ ≤ 1 / 2 := by
    simp only [z, norm_smul, Real.norm_eq_abs]
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
    linarith [norm_add_le a b]
  have hU : IsOpen {y : Plane | 0 < cross a y ∧ cross b y < 0} :=
    (isOpen_lt continuous_const (continuous_cross_right a)).inter
      (isOpen_lt (continuous_cross_right b) continuous_const)
  have hsub : Metric.ball z (δ / 4) ⊆ As ⟨p, hp⟩ := by
    intro x hx
    rw [Metric.mem_ball, dist_eq_norm] at hx
    have e1 := abs_cross_le a (x - z)
    have e2 := abs_cross_le b (x - z)
    rw [ha1, one_mul, cross_sub_right] at e1
    rw [hb1, one_mul, cross_sub_right] at e2
    refine ⟨interior_maximal (fun y hy => PlanarNorm.mem_facetCone_of_cross hp ha hb (by linarith)
      hy.1.le hy.2.le) hU ⟨?_, ?_⟩, ?_⟩
    · linarith [(abs_le.1 e1).1]
    · linarith [(abs_le.1 e2).2]
    · rw [mem_ball_zero_iff]
      linarith [norm_sub_norm_le x z]
  show ε ≤ volume (As ⟨p, hp⟩)
  calc ε = volume (Metric.ball z (δ / 4)) := (Measure.addHaar_ball_center volume z (δ / 4)).symm
    _ ≤ volume (As ⟨p, hp⟩) := measure_mono hsub

/-- **Step of Proposition 2.5** (with the angle `θ₀` of the support claim): `tan θ₀(p) ≥ K` gives
`p ∈ 𝒩*(δ)` with `δ = K/(2(K + 1))`. With `c = ⟨w_p, v_p⟩`, `s = w_p × v_p`: `tan θ₀(p) = (1 + c)/s ≥ K` and
`s² = (1 - c)(1 + c)` give `(1 + c)(1 + K²) ≥ 2K²`; the unit vectors `v_p` and `b = (v_p + w_p)^⊥/‖v_p + w_p‖` lie
in `𝒬_p` and `v_p × b = (1 + c)/√(2(1 + c)) > δ`. -/
theorem prop25TanToWideStep : Prop25TanToWideStep := by
  intro φ K hK
  refine ⟨K / (2 * (K + 1)), by positivity, fun p hp hKp => ?_⟩
  obtain ⟨hw, hv, hs, -⟩ := PlanarNorm.isFlatConeBasis_flatW_flatV hp
  have hQ := PlanarNorm.facetCone_eq_setOf_cross hp
  obtain ⟨hsq, hlo, hhi⟩ := cross_sq_eq_and_abs_inner_lt hw hv hs
  rw [lemma22TanStep _ _ hw hv hs] at hKp
  have hc1 : 0 < 1 + ⟪φ.flatW p, φ.flatV p⟫_ℝ := by linarith
  have hKs : K * cross (φ.flatW p) (φ.flatV p) ≤ 1 + ⟪φ.flatW p, φ.flatV p⟫_ℝ := (le_div_iff₀ hs).1 hKp
  have hmain : 2 * K ^ 2 ≤ (1 + ⟪φ.flatW p, φ.flatV p⟫_ℝ) * (1 + K ^ 2) := by
    have h1 : K ^ 2 * cross (φ.flatW p) (φ.flatV p) ^ 2 ≤ (1 + ⟪φ.flatW p, φ.flatV p⟫_ℝ) ^ 2 := by
      have := mul_le_mul hKs hKs (by positivity) hc1.le; nlinarith
    rw [hsq] at h1
    have h2 : K ^ 2 * (1 - ⟪φ.flatW p, φ.flatV p⟫_ℝ) ≤ 1 + ⟪φ.flatW p, φ.flatV p⟫_ℝ := by
      refine le_of_mul_le_mul_left ?_ hc1
      nlinarith
    nlinarith
  have hN2 : ‖φ.flatV p + φ.flatW p‖ ^ 2 = 2 * (1 + ⟪φ.flatW p, φ.flatV p⟫_ℝ) := by
    rw [norm_add_sq_real, hv, hw, real_inner_comm (φ.flatW p) (φ.flatV p)]; ring
  have hN : 0 < ‖φ.flatV p + φ.flatW p‖ := by
    by_contra h
    have h0 : ‖φ.flatV p + φ.flatW p‖ = 0 := le_antisymm (not_lt.1 h) (norm_nonneg _)
    rw [h0] at hN2; linarith
  set N := ‖φ.flatV p + φ.flatW p‖
  set b : Plane := N⁻¹ • perp (φ.flatV p + φ.flatW p)
  have hvb : cross (φ.flatV p) b = N⁻¹ * (1 + ⟪φ.flatW p, φ.flatV p⟫_ℝ) := by
    rw [cross_smul_right, cross_perp_right, inner_add_right, real_inner_self_eq_norm_sq, hv,
      real_inner_comm (φ.flatW p) (φ.flatV p)]; ring
  have hwb : cross (φ.flatW p) b = N⁻¹ * (1 + ⟪φ.flatW p, φ.flatV p⟫_ℝ) := by
    rw [cross_smul_right, cross_perp_right, inner_add_right, real_inner_self_eq_norm_sq, hw]; ring
  have hb1 : ‖b‖ = 1 := by
    rw [norm_smul, norm_perp, norm_inv, Real.norm_eq_abs, abs_of_pos hN, inv_mul_cancel₀ hN.ne']
  have hpos : 0 < N⁻¹ * (1 + ⟪φ.flatW p, φ.flatV p⟫_ℝ) := by positivity
  refine ⟨hp, φ.flatV p, ?_, b, ?_, hv, hb1, ?_⟩
  · rw [hQ]; exact ⟨by simp only [cross]; nlinarith, hs.le⟩
  · rw [hQ]; exact ⟨hvb ▸ hpos.le, hwb ▸ hpos.le⟩
  · rw [hvb, abs_of_pos hpos, ← div_eq_inv_mul, lt_div_iff₀ hN]
    refine (le_abs_self _).trans_lt (abs_lt_of_sq_lt_sq ?_ hc1.le)
    rw [mul_pow, hN2]
    have h2 : 2 * (K / (2 * (K + 1))) ^ 2 < 1 + ⟪φ.flatW p, φ.flatV p⟫_ℝ := by
      rw [div_pow, mul_div_assoc', div_lt_iff₀ (by positivity)]
      nlinarith [mul_lt_mul_of_pos_left (by nlinarith : 1 + K ^ 2 < (2 * (K + 1)) ^ 2) hc1]
    nlinarith

/-- **Step of Proposition 2.6**: `H̄_φ` is lower semicontinuous, as the maximum of `0` and of the
supremum of the continuous terms `ξ ↦ ⟨ξ, v_p⟩⟨ξ, w_p⟩/|v_p × w_p|`. -/
theorem prop26LowerSemicontinuousStep : Prop26LowerSemicontinuousStep := by
  intro φ
  have h : φ.effHamiltonianE = fun ξ => max (⨆ p ∈ φ.cornerSet, (φ.cornerTerm p ξ : EReal)) 0 :=
    funext PlanarNorm.effHamiltonianE_eq_max
  rw [h]
  exact (lowerSemicontinuous_biSup fun p _ =>
    (continuous_coe_real_ereal.comp (PlanarNorm.continuous_cornerTerm p)).lowerSemicontinuous).sup
      lowerSemicontinuous_const

/-- **Proposition 2.5** (`prop:hj-finite-set`). -/
theorem prop25 : Prop25Stmt :=
  prop25_of_steps lemma22LocalBoundednessCorrected prop25WideFiniteStep prop25TanToWideStep

/-- **Proposition 2.6**, from Propositions 2.3 and 2.4. -/
theorem prop26_of_prop23_prop24 (h23 : Prop23KeyDualityStmt) (h24 : Prop24NoncoerciveStmt) :
    Prop26ContinuityStmt :=
  prop26_of_prop23_prop24_prop25 prop26LowerSemicontinuousStep h23 h24 prop25

end ParetoPeeling
