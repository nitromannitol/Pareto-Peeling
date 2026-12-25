import ParetoPeeling.Steps.Thm81.ComparisonSteps
import ParetoPeeling.Proofs.Thm81.ComparisonDecrease
import ParetoPeeling.Proofs.Thm81.ComparisonInfConv
import ParetoPeeling.Proofs.Thm81.ComparisonInfConvFW
import ParetoPeeling.Proofs.Thm81.CompCoreAlgebra
import ParetoPeeling.Proofs.Thm81.CompCoreTransfer
import ParetoPeeling.Proofs.Thm81.CompCoreHamiltonian
import ParetoPeeling.Proofs.Thm81.CompCoreMaxGap
import ParetoPeeling.Proofs.Thm81.CompCoreContact

/-! # Theorem 8.1 comparison core: proof of `Thm81CompCore`

The deterministic comparison with every
efficient-level supersolution: a bounded, nonnegative, upper semicontinuous `a`, vanishing off
`U`, with the cone-gap upper test, lies below every `b` in `S_U`.

Suppose `b x0 < a x0`. Choose `t = a x0 - b x0`, `l = 1 + t / (2 (b x0 + 1)) > 1`, the compact
set `E = {a ≥ t/2} ⊆ U` with thickening `δ0 ⊆ U`, and `ε, θ` small. The doubled function
`F(x, y) = a x - l b_ε y - ‖x - y‖² / (2θ)` has a global maximum `(x, y)` (`compCore_exists_global_max`),
with `x ∈ E`, `‖x - y‖ ≤ δ0/4`. The contact lemma `compCore_contact` gives `1 ≤ H G` with
`G = (θ l)⁻¹ • (x - y)`, and two-sided quadratic bounds for `b_ε` at `y`. Since `H (l G) > 1`,
evenness gives a signed cone with `1 < h_K(-p)^d`, `p = θ⁻¹ • (x - y)`, and `p` is strictly
negative on `K \ {0}`. The decrease lemma then gives `a (x + q) < a x` on `K \ {0}`, the gap
follows, and the quadratic upper test of `a` at `x` with gradient `p` contradicts
`ConeGapUpperTest`. -/

open Set Metric Filter
open scoped InnerProductSpace Topology ContDiff

namespace ParetoPeeling.HigherDim

theorem thm81CompCore : Thm81CompCore := by
  unfold Thm81CompCore
  intro d hd g hg hL hH U hU hbd _hEff a hausc hbdd hnn hzero hgap b hb x0
  by_contra hcon
  have hx0 : b x0 < a x0 := not_le.mp hcon
  have hd0 : d ≠ 0 := by omega
  have hb0 : ∀ x, 0 ≤ b x := hb.2.1
  have hlsc : LowerSemicontinuous b := hb.2.2.1
  have hFW : HasFiniteWitnessProperty b := hb.2.2.2.2.2
  obtain ⟨Cb, hCb⟩ := hb.1
  obtain ⟨Ca, hCa⟩ := hbdd
  have hbx0 : 0 ≤ b x0 := hb0 x0
  have hCb0 : 0 ≤ Cb := hbx0.trans (hCb x0)
  have hCa0 : 0 ≤ Ca := (hnn x0).trans (hCa x0)
  -- the gap `t` and the multiplier `l > 1`
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = a x0 - b x0 := ⟨_, rfl⟩
  have htpos : 0 < t := by rw [ht]; linarith
  obtain ⟨l, hl⟩ : ∃ l : ℝ, l = 1 + t / (2 * (b x0 + 1)) := ⟨_, rfl⟩
  have hdiv : 0 < t / (2 * (b x0 + 1)) := div_pos htpos (by linarith)
  have hl1 : 1 < l := by rw [hl]; linarith
  have hl0 : 0 < l := by linarith
  have hlne : l ≠ 0 := hl0.ne'
  have hlb : l * b x0 ≤ b x0 + t / 2 := by
    have e : t / (2 * (b x0 + 1)) * (b x0 + 1) = t / 2 := by
      field_simp
    have h1 : t / (2 * (b x0 + 1)) * b x0 ≤ t / (2 * (b x0 + 1)) * (b x0 + 1) :=
      mul_le_mul_of_nonneg_left (by linarith) hdiv.le
    rw [hl, add_mul, one_mul]
    linarith [h1, e]
  -- the compact set `E = {a ≥ t/2}` inside `U`, and its thickening
  obtain ⟨E, hE⟩ : ∃ E : Set (Space d), E = a ⁻¹' Ici (t / 2) := ⟨_, rfl⟩
  have memE : ∀ x, t / 2 ≤ a x → x ∈ E := fun x hx => by rw [hE]; exact hx
  have hEclosed : IsClosed E := by rw [hE]; exact hausc.isClosed_preimage (t / 2)
  have hEU : E ⊆ U := by
    intro x hx
    rw [hE] at hx
    by_contra hxU
    have h0 := hzero x hxU
    have hx' : t / 2 ≤ a x := hx
    linarith
  have hEbdd : Bornology.IsBounded E := hbd.subset hEU
  have hEcpt : IsCompact E := Metric.isCompact_of_isClosed_isBounded hEclosed hEbdd
  obtain ⟨δ0, hδ0, hthick⟩ := hEcpt.exists_thickening_subset_open hU hEU
  -- the parameters `ε` and `θ`
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = (δ0 / 4) ^ 2 / (2 * (Cb + 1)) := ⟨_, rfl⟩
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, θ = (δ0 / 4) ^ 2 / (2 * (Ca + 1)) := ⟨_, rfl⟩
  have hε0 : 0 < ε := by rw [hε]; positivity
  have hθ0 : 0 < θ := by rw [hθ]; positivity
  have hθne : θ ≠ 0 := hθ0.ne'
  have hεC : 2 * ε * Cb ≤ (δ0 / 4) ^ 2 := by
    have e : 2 * ε * (Cb + 1) = (δ0 / 4) ^ 2 := by
      rw [hε]
      field_simp
    linarith
  have hθC : 2 * θ * Ca ≤ (δ0 / 4) ^ 2 := by
    have e : 2 * θ * (Ca + 1) = (δ0 / 4) ^ 2 := by
      rw [hθ]
      field_simp
    linarith
  -- the doubled function
  have hbεc : Continuous (generalInfConvolution b ε) :=
    generalInfConvolution_continuous hb0 hlsc hCb hε0
  obtain ⟨F, hF⟩ : ∃ F : Space d × Space d → ℝ, F = fun p =>
      a p.1 - l * generalInfConvolution b ε p.2 - ‖p.1 - p.2‖ ^ 2 / (2 * θ) := ⟨_, rfl⟩
  have hFval : ∀ x y : Space d,
      F (x, y) = a x - l * generalInfConvolution b ε y - ‖x - y‖ ^ 2 / (2 * θ) := by
    intro x y
    rw [hF]
  have hΦ : UpperSemicontinuous F := by
    have h1 : UpperSemicontinuous (fun p : Space d × Space d => a p.1) :=
      hausc.comp continuous_fst
    have h2 : UpperSemicontinuous
        (fun p : Space d × Space d => -(l * generalInfConvolution b ε p.2)) :=
      (Continuous.neg (continuous_const.mul (hbεc.comp continuous_snd))).upperSemicontinuous
    have h3 : UpperSemicontinuous
        (fun p : Space d × Space d => -(‖p.1 - p.2‖ ^ 2 / (2 * θ))) :=
      (Continuous.neg (by fun_prop)).upperSemicontinuous
    have h4 := (h1.add h2).add h3
    have heq : F = fun p : Space d × Space d =>
        (a p.1 + -(l * generalInfConvolution b ε p.2)) + -(‖p.1 - p.2‖ ^ 2 / (2 * θ)) := by
      rw [hF]
      funext p
      ring
    rw [heq]
    exact h4
  -- the value at the diagonal point `(x0, x0)`
  have hM0 : t / 2 ≤ F (x0, x0) := by
    rw [hFval, sub_self, norm_zero]
    have h1 : l * generalInfConvolution b ε x0 ≤ l * b x0 :=
      mul_le_mul_of_nonneg_left (generalInfConvolution_bounds hb0 hε0 x0).2 hl0.le
    have h0 : (0 : ℝ) ^ 2 / (2 * θ) = 0 := by simp
    rw [h0]
    have h2 : a x0 = b x0 + t := by rw [ht]; ring
    linarith
  -- the superlevel set `{F ≥ F(x0, x0)}` lies in a fixed compact set
  have hbound : ∀ x y : Space d, F (x0, x0) ≤ F (x, y) → t / 2 ≤ a x ∧ ‖x - y‖ ≤ δ0 / 4 := by
    intro x y hxy
    rw [hFval x y] at hxy
    have hQ0 : 0 ≤ ‖x - y‖ ^ 2 / (2 * θ) := by positivity
    have hL0 : 0 ≤ l * generalInfConvolution b ε y :=
      mul_nonneg hl0.le (generalInfConvolution_bounds hb0 hε0 y).1
    have hax : t / 2 ≤ a x := by linarith
    refine ⟨hax, ?_⟩
    have hQle : ‖x - y‖ ^ 2 / (2 * θ) ≤ Ca := by linarith [hCa x]
    have hsq : ‖x - y‖ ^ 2 ≤ 2 * θ * Ca := by
      rw [div_le_iff₀ (by positivity)] at hQle
      linarith
    have hsq' : ‖x - y‖ ^ 2 ≤ (δ0 / 4) ^ 2 := by linarith
    nlinarith [norm_nonneg (x - y)]
  have hK0 : IsCompact (E ×ˢ Metric.cthickening (δ0 / 4) E) :=
    hEcpt.prod hEcpt.cthickening
  have hsubset : ∀ p : Space d × Space d, F (x0, x0) ≤ F p →
      p ∈ E ×ˢ Metric.cthickening (δ0 / 4) E := by
    rintro ⟨x, y⟩ hp
    obtain ⟨hax, hxy⟩ := hbound x y hp
    refine ⟨memE x hax, ?_⟩
    exact mem_cthickening_of_dist_le y x (δ0 / 4) E (memE x hax)
      (by rw [dist_comm, dist_eq_norm]; exact hxy)
  -- the global doubled maximum
  obtain ⟨p0, hpmax⟩ := compCore_exists_global_max hΦ hK0 (p0 := (x0, x0)) (M0 := F (x0, x0))
    le_rfl hsubset
  obtain ⟨x, y⟩ := p0
  have hmax : ∀ x' y' : Space d,
      a x' - l * generalInfConvolution b ε y' - ‖x' - y'‖ ^ 2 / (2 * θ) ≤
        a x - l * generalInfConvolution b ε y - ‖x - y‖ ^ 2 / (2 * θ) := by
    intro x' y'
    have h1 := hpmax (x', y')
    rw [hFval, hFval] at h1
    exact h1
  obtain ⟨hax_t, hxy_small⟩ := hbound x y (hpmax (x0, x0))
  have hxE : x ∈ E := memE x hax_t
  have hxU : x ∈ U := hEU hxE
  have hax_pos : 0 < a x := by linarith
  -- the minimizing displacement `s` at `y`
  obtain ⟨s, hs⟩ := generalInfConvolution_exists_minimizer hb0 hlsc hε0 y
  have hs_sq : ‖s‖ ^ 2 ≤ 2 * ε * b y := generalInfConvolution_minimizer_sq_le hb0 hε0 hs
  have hs_small : ‖s‖ ≤ δ0 / 4 := by
    have h1 : 2 * ε * b y ≤ 2 * ε * Cb := mul_le_mul_of_nonneg_left (hCb y) (by positivity)
    have h2 : ‖s‖ ^ 2 ≤ (δ0 / 4) ^ 2 := by linarith
    nlinarith [norm_nonneg s]
  have hz : y - s ∈ U := by
    apply hthick
    rw [mem_thickening_iff]
    refine ⟨x, hxE, ?_⟩
    rw [dist_eq_norm]
    have e : y - s - x = (y - x) - s := by abel
    rw [e]
    have h1 := norm_sub_le (y - x) s
    rw [norm_sub_rev y x] at h1
    linarith
  -- the contact: transfer and two-sided quadratic bounds
  obtain ⟨hG1, hup, hlow⟩ := compCore_contact hb hε0 hθ0 hl0 hmax hs hz
  obtain ⟨G, hG⟩ : ∃ G : Space d, G = (θ * l)⁻¹ • (x - y) := ⟨_, rfl⟩
  obtain ⟨p, hp⟩ : ∃ p : Space d, p = θ⁻¹ • (x - y) := ⟨_, rfl⟩
  rw [← hG] at hG1 hup hlow
  have hpG : p = l • G := by
    rw [hp, hG, smul_smul]
    congr 1
    field_simp
  -- the Hamiltonian at `p`, and a signed cone for `-p`
  have hHp : 1 < chainHamiltonian g p := by
    have h1 := hH.2.2.2 l hl0.le G
    rw [← hpG] at h1
    have h2 : 1 < l ^ d := one_lt_pow₀ hl1 hd0
    have h3 : l ^ d ≤ l ^ d * chainHamiltonian g G :=
      le_mul_of_one_le_right (by positivity) hG1
    linarith
  have hHnp : 1 < chainHamiltonian g (-p) := by
    rw [hH.2.2.1 p]
    exact hHp
  obtain ⟨ks, hks⟩ := compCore_exists_cone_of_chain_gt_one g hHnp
  have hgpos : ∀ q ∈ interior (linfCone ks.1 ks.2), 0 < g ks q := fun q hq => (hg ks).2.2.1 q hq
  have hcpos : 0 < coneHamiltonian (linfCone ks.1 ks.2) (g ks) (-p) :=
    lt_trans zero_lt_one
      (compCore_one_lt_of_pow_gt_one (compCore_coneHamiltonian_nonneg hgpos (-p)) hks)
  -- `p` is strictly negative on the cone `K \ {0}` with `K = linfCone ks`
  have hneg : ∀ q ∈ linfCone ks.1 ks.2, q ≠ 0 → ⟪G, q⟫_ℝ < 0 := by
    intro q hq hq0
    have hv := hL ks (-p) hcpos q hq hq0
    rw [inner_neg_left] at hv
    have hGp : G = l⁻¹ • p := by
      rw [hpG, smul_smul, inv_mul_cancel₀ hlne, one_smul]
    rw [hGp, real_inner_smul_left]
    have hinv : 0 < l⁻¹ := inv_pos.2 hl0
    exact mul_neg_of_pos_of_neg hinv (by linarith)
  -- the decrease of the inf-convolution along the cone
  have hFWb : HasFiniteWitnessProperty (generalInfConvolution b ε) :=
    generalInfConvolution_hasFiniteWitnessProperty hb0 hFW hε0
  have hC0 : 0 ≤ (2 * ε)⁻¹ + (2 * θ * l)⁻¹ := by positivity
  have hdec : ∀ q ∈ linfCone ks.1 ks.2, q ≠ 0 →
      generalInfConvolution b ε (y + q) < generalInfConvolution b ε y :=
    fun q hq hq0 => decrease_of_finiteWitness hFWb hC0 hup hlow hneg hq hq0
  -- strict decrease of `a` along the cone, hence the uniform gap
  have hadec : ∀ q ∈ linfCone ks.1 ks.2, q ≠ 0 → a (x + q) < a x := by
    intro q hq hq0
    have h1 := hmax (x + q) (y + q)
    rw [add_sub_add_right_eq_sub] at h1
    have h2 := mul_lt_mul_of_pos_left (hdec q hq hq0) hl0
    linarith
  have hgapK := compCore_gap_of_strict_decrease hausc hbd
    (compCore_linfCone_isClosed ks.1 ks.2) hadec
  -- the quadratic upper test of `a` at `x` with gradient `p`
  obtain ⟨ψ, hψ⟩ : ∃ ψ : Space d → ℝ, ψ = fun w =>
      (a x - (2 * θ)⁻¹ * ‖x - y‖ ^ 2) + (2 * θ)⁻¹ * ‖w - y‖ ^ 2 := ⟨_, rfl⟩
  have hψtouch : ∀ w, a w ≤ ψ w := by
    intro w
    have h1 := hmax w y
    have e : ‖w - y‖ ^ 2 / (2 * θ) = (2 * θ)⁻¹ * ‖w - y‖ ^ 2 := by ring
    have e' : ‖x - y‖ ^ 2 / (2 * θ) = (2 * θ)⁻¹ * ‖x - y‖ ^ 2 := by ring
    rw [e, e'] at h1
    rw [hψ]
    show a w ≤ (a x - (2 * θ)⁻¹ * ‖x - y‖ ^ 2) + (2 * θ)⁻¹ * ‖w - y‖ ^ 2
    linarith
  have hψx : ψ x = a x := by
    rw [hψ]
    ring
  have hψsmooth : IsSmoothTestFunctionAt ψ x := by
    rw [hψ]
    exact compCore_quadratic_isSmoothTestFunctionAt _ _ _ _
  have hgradψ : gradient ψ x = p := by
    rw [hψ, compCore_quadratic_gradient, hp]
    congr 1
    ring
  have hneg' : ∀ q ∈ linfCone ks.1 ks.2, q ≠ 0 → ⟪gradient ψ x, q⟫_ℝ < 0 := by
    intro q hq hq0
    rw [hgradψ]
    have hv := hL ks (-p) hcpos q hq hq0
    rw [inner_neg_left] at hv
    linarith
  have hψtest : ∃ r > 0, (∀ w ∈ Metric.closedBall x r, a w ≤ ψ w) ∧ ψ x = a x :=
    ⟨1, one_pos, fun w _ => hψtouch w, hψx⟩
  -- the cone-gap upper test forces `coneHamiltonian (-p)^d ≤ 1`, a contradiction
  have hcontra := hgap x hxU hax_pos ψ hψsmooth hψtest ks hneg' hgapK
  rw [hgradψ] at hcontra
  linarith

end ParetoPeeling.HigherDim
