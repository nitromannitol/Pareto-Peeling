import ParetoPeeling.Statements.Thm11General
import ParetoPeeling.Steps.Corrected.ConstantConvexDirichlet
import ParetoPeeling.Steps.Corrected.ConstantConvexTangent
import ParetoPeeling.Steps.Corrected.GeneralCorollaries
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.TangentCone.Real

/-! # Theorem J: densities depending on the homogeneous support envelope

Let `V = constantConvexEnvelope φ U 1` be the homogeneous support envelope, the
Dirichlet solution of `H̄(DV) = 1` (Theorem A), and let `T = sup V(Ū)`. For a
positive bounded continuous `F` on `(0, T]` put `f = F ∘ V` and
`w = G ∘ V` with the level primitive `G(t) = ∫₀ᵗ √F`.

The viscosity solution property of `w` is the chain rule for viscosity
solutions under the increasing reparametrization `G`, proved here directly
from the structure of `V`, so that no `C¹` test functions are needed:
* subsolution: an upper test `ψ` of `w` at `x₀` gives, along segments and by
  concavity of `V`, the global supporting plane `V ≤ V(x₀) + ⟨Dψ(x₀)/√F(V x₀), · - x₀⟩`
  on `Ū`; the affine function of this plane is a smooth upper test of `V`;
* supersolution: at `x₀` the envelope is touched from above by an active
  affine support bound `g` with `H̄(-Dg) = 1`; a lower test `ψ` of `w` makes
  `G ∘ g - ψ` locally minimal at `x₀` on the half plane `{g ≤ T}`, which
  forces `Dψ(x₀) = -λ Dg` with `λ ≥ √F(V x₀)`.
Only the derivative of `G` within `[0, T]` is used, so no value of `F` at `0`
or beyond `T` enters.
-/

open MeasureTheory Filter Set Metric
open scoped InnerProductSpace Topology Interval

namespace ParetoPeeling

/-! ## The level primitive -/

/-- The level primitive `t ↦ ∫₀ᵗ √F`, the change of dependent variable of
Theorem J. -/
noncomputable def levelPrimitive (F : ℝ → ℝ) (t : ℝ) : ℝ :=
  intervalIntegral (fun s => Real.sqrt (F s)) 0 t volume

theorem intervalIntegrable_sqrt_of_bounded {F : ℝ → ℝ} {T M : ℝ} (hT : 0 ≤ T)
    (hFc : ContinuousOn F (Ioc 0 T)) (hFM : ∀ s ∈ Ioc 0 T, F s ≤ M) {a b : ℝ}
    (ha : a ∈ Icc 0 T) (hb : b ∈ Icc 0 T) :
    IntervalIntegrable (fun s => Real.sqrt (F s)) volume a b := by
  have hI : IntegrableOn (fun s => Real.sqrt (F s)) (Ioc 0 T) volume := by
    refine ⟨hFc.sqrt.aestronglyMeasurable measurableSet_Ioc, ?_⟩
    refine HasFiniteIntegral.restrict_of_bounded (C := Real.sqrt M) measure_Ioc_lt_top ?_
    refine ae_restrict_of_forall_mem measurableSet_Ioc fun s hs => ?_
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_sqrt (hFM s hs)
  have h0T : IntervalIntegrable (fun s => Real.sqrt (F s)) volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).2 hI
  refine h0T.mono_set (uIcc_subset_uIcc ?_ ?_)
  · rw [uIcc_of_le hT]; exact ha
  · rw [uIcc_of_le hT]; exact hb

theorem levelPrimitive_monotoneOn {F : ℝ → ℝ} {T M : ℝ} (hT : 0 ≤ T)
    (hFc : ContinuousOn F (Ioc 0 T)) (hFM : ∀ s ∈ Ioc 0 T, F s ≤ M) :
    MonotoneOn (levelPrimitive F) (Icc 0 T) := by
  intro a ha b hb hab
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT⟩
  unfold levelPrimitive
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_sqrt_of_bounded hT hFc hFM h0 ha)
    (intervalIntegrable_sqrt_of_bounded hT hFc hFM ha hb)]
  have : 0 ≤ ∫ s in a..b, Real.sqrt (F s) :=
    intervalIntegral.integral_nonneg hab fun s _ => Real.sqrt_nonneg _
  linarith

theorem levelPrimitive_continuousOn {F : ℝ → ℝ} {T M : ℝ} (hT : 0 ≤ T)
    (hFc : ContinuousOn F (Ioc 0 T)) (hFM : ∀ s ∈ Ioc 0 T, F s ≤ M) :
    ContinuousOn (levelPrimitive F) (Icc 0 T) := by
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT⟩
  have h := intervalIntegral.continuousOn_primitive_interval'
    (intervalIntegrable_sqrt_of_bounded hT hFc hFM h0 ⟨hT, le_rfl⟩)
    (show (0 : ℝ) ∈ [[0, T]] by rw [uIcc_of_le hT]; exact h0)
  rw [uIcc_of_le hT] at h
  exact h

theorem levelPrimitive_zero (F : ℝ → ℝ) : levelPrimitive F 0 = 0 :=
  intervalIntegral.integral_same

/-- The derivative of the level primitive within `[0, T]` at a positive level. -/
theorem levelPrimitive_hasDerivWithinAt {F : ℝ → ℝ} {T M : ℝ}
    (hFc : ContinuousOn F (Ioc 0 T)) (hFM : ∀ s ∈ Ioc 0 T, F s ≤ M) {t : ℝ}
    (ht : t ∈ Ioc 0 T) :
    HasDerivWithinAt (levelPrimitive F) (Real.sqrt (F t)) (Icc 0 T) t := by
  have hT : 0 ≤ T := ht.1.le.trans ht.2
  have htI : t ∈ Icc 0 T := Ioc_subset_Icc_self ht
  haveI : Fact (t ∈ Icc 0 T) := ⟨htI⟩
  have hmem : Ioc 0 T ∈ 𝓝[Icc 0 T] t := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds ht.1)]
      with s hs hs0
    exact ⟨hs0, hs.2⟩
  show HasDerivWithinAt (fun u => ∫ s in (0 : ℝ)..u, Real.sqrt (F s)) _ _ _
  exact intervalIntegral.integral_hasDerivWithinAt_right
    (intervalIntegrable_sqrt_of_bounded hT hFc hFM ⟨le_rfl, hT⟩ htI)
    ⟨Ioc 0 T, hmem, hFc.sqrt.aestronglyMeasurable measurableSet_Ioc⟩
    ((hFc.sqrt t ht).mono_of_mem_nhdsWithin hmem)

/-! ## Linear algebra -/

/-- A vector nonpositive on the closed half plane `⟨p, ·⟩ ≥ 0` is a
nonpositive multiple of `p`. -/
theorem exists_nonpos_smul_of_inner_nonpos {p a : Plane} (hp : p ≠ 0)
    (h : ∀ d : Plane, 0 ≤ ⟪p, d⟫_ℝ → ⟪a, d⟫_ℝ ≤ 0) : ∃ μ : ℝ, μ ≤ 0 ∧ a = μ • p := by
  have hpp : 0 < ⟪p, p⟫_ℝ := real_inner_self_pos.2 hp
  set μ : ℝ := ⟪a, p⟫_ℝ / ⟪p, p⟫_ℝ with hμ
  set e : Plane := a - μ • p with he
  have hpe : ⟪p, e⟫_ℝ = 0 := by
    rw [he, inner_sub_right, real_inner_smul_right, real_inner_comm a p, hμ,
      div_mul_cancel₀ _ hpp.ne']
    ring
  have h1 := h e hpe.ge
  have h2 := h (-e) (by rw [inner_neg_right, hpe, neg_zero])
  rw [inner_neg_right] at h2
  have hee : ⟪e, e⟫_ℝ = 0 := by
    conv_lhs => rw [he]
    rw [inner_sub_left, real_inner_smul_left, hpe]
    linarith
  have he0 : e = 0 := inner_self_eq_zero.1 hee
  refine ⟨μ, ?_, ?_⟩
  · have hap := h p hpp.le
    exact div_nonpos_of_nonpos_of_nonneg hap hpp.le
  · exact sub_eq_zero.1 (he ▸ he0)

/-! ## Supporting planes of the homogeneous support envelope -/

/-- A global supporting plane of the homogeneous support envelope at an
interior point has slope of effective Hamiltonian at most one: its affine
function is a smooth upper test. -/
theorem effHamiltonian_le_one_of_supporting (φ : PlanarNorm) (hφ : φ.HasBoundaryFacet)
    {U : Set Plane} (hUo : IsOpen U) (hUb : Bornology.IsBounded U) (hUconv : Convex ℝ U)
    {x q : Plane} (hx : x ∈ U)
    (hq : ∀ y ∈ closure U, constantConvexEnvelope φ U 1 y ≤
      constantConvexEnvelope φ U 1 x + ⟪q, y - x⟫_ℝ) :
    φ.effHamiltonian q ≤ 1 := by
  set v := constantConvexEnvelope φ U 1
  obtain ⟨δ, hδ, hδU⟩ := Metric.mem_nhds_iff.mp (hUo.mem_nhds hx)
  let ψ : Plane → ℝ := fun y => (-1) * ((⟪q, x⟫_ℝ - v x) - ⟪q, y⟫_ℝ)
  have hψ : IsSmoothTestFunctionAt ψ x :=
    ⟨univ, univ_mem, (contDiff_const.mul (contDiff_const.sub
      (contDiff_const.inner ℝ contDiff_id))).contDiffOn⟩
  have htouch : TouchesFromAbove ψ v x := by
    refine ⟨δ / 2, by linarith, fun y hy => ?_, by simp [ψ]⟩
    have hyU : y ∈ closure U :=
      subset_closure (hδU ((closedBall_subset_ball (by linarith)) hy))
    have := hq y hyU
    rw [inner_sub_right] at this
    simp only [ψ]
    linarith
  have hgrad : gradient ψ x = q := by
    have := (hasGradientAt_support_affine (-1) (⟪q, x⟫_ℝ - v x) q x).gradient
    simpa [ψ] using this
  have h := (constantConvexEnvelope_subsolution φ hφ hUo hUb hUconv one_pos).2 x hx ψ hψ htouch
  rwa [hgrad] at h

/-! ## The reparametrized envelope -/

section Level

variable (φ : PlanarNorm) (hφ : φ.HasBoundaryFacet) {U : Set Plane} (hUo : IsOpen U)
  (hUb : Bornology.IsBounded U) (hUne : U.Nonempty) (hUconv : Convex ℝ U)
  (hcomp : IsCompatible φ U) {F : ℝ → ℝ} {T M : ℝ}
  (hVT : ∀ x ∈ closure U, constantConvexEnvelope φ U 1 x ≤ T)
  (hFc : ContinuousOn F (Ioc 0 T)) (hFpos : ∀ s ∈ Ioc 0 T, 0 < F s)
  (hFM : ∀ s ∈ Ioc 0 T, F s ≤ M)

include hφ hUo hUb hVT in
theorem constantConvexEnvelope_mem_Ioc {x : Plane} (hx : x ∈ U) :
    constantConvexEnvelope φ U 1 x ∈ Ioc 0 T := by
  obtain ⟨δ, hδ, hδU⟩ := Metric.mem_nhds_iff.mp (hUo.mem_nhds hx)
  have hball : closedBall x (δ / 2) ⊆ closure U :=
    (closedBall_subset_ball (by linarith)).trans (hδU.trans subset_closure)
  exact ⟨constantConvexEnvelope_pos_of_closedBall_subset φ hφ hUb (by linarith) one_pos hball,
    hVT x (subset_closure hx)⟩

include hUb hVT in
theorem constantConvexEnvelope_mem_Icc {x : Plane} (hx : x ∈ closure U) :
    constantConvexEnvelope φ U 1 x ∈ Icc 0 T :=
  ⟨constantConvexEnvelope_nonneg φ hUb 1 hx, hVT x hx⟩

include hφ hUo hUb hUconv hVT hFc hFpos hFM in
/-- Viscosity subsolution property of `G ∘ V`. -/
theorem levelEnvelope_subsolution_test {x : Plane} (hx : x ∈ U) {ψ : Plane → ℝ}
    (hψ : IsSmoothTestFunctionAt ψ x)
    (htouch : TouchesFromAbove ψ (fun y => levelPrimitive F (constantConvexEnvelope φ U 1 y)) x) :
    φ.effHamiltonian (gradient ψ x) ≤ F (constantConvexEnvelope φ U 1 x) := by
  set v := constantConvexEnvelope φ U 1 with hv
  set G := levelPrimitive F
  have ht₀ : v x ∈ Ioc 0 T := constantConvexEnvelope_mem_Ioc φ hφ hUo hUb hVT hx
  have hT : 0 ≤ T := ht₀.1.le.trans ht₀.2
  set k := Real.sqrt (F (v x)) with hk
  have hkpos : 0 < k := Real.sqrt_pos.2 (hFpos _ ht₀)
  have hGd := levelPrimitive_hasDerivWithinAt hFc hFM ht₀
  have hGmono := levelPrimitive_monotoneOn hT hFc hFM
  have hxc : x ∈ closure U := subset_closure hx
  obtain ⟨r, hr, hle, heq⟩ := htouch
  have hq : ∀ y ∈ closure U, v y ≤ v x + ⟪k⁻¹ • gradient ψ x, y - x⟫_ℝ := by
    intro y hy
    set d := y - x
    set a := v y - v x
    let g : ℝ → ℝ := fun t => ψ (x + t • d) - G (v x + t * a)
    have hevent : ∀ᶠ t : ℝ in 𝓝 0, x + t • d ∈ closedBall x r := by
      have hp : Tendsto (fun t : ℝ => x + t • d) (𝓝 0) (𝓝 x) := by
        have hc : Continuous (fun t : ℝ => x + t • d) := by fun_prop
        simpa using hc.continuousAt.tendsto (x := 0)
      exact hp (closedBall_mem_nhds x hr)
    have hvx := constantConvexEnvelope_mem_Icc φ hUb hVT hxc
    have hvy := constantConvexEnvelope_mem_Icc φ hUb hVT hy
    have hmaps : MapsTo (fun t : ℝ => v x + t * a) (Icc 0 1) (Icc 0 T) := by
      intro t ht
      simp only [a, mem_Icc] at hvx hvy ht ⊢
      constructor <;> nlinarith
    have hlocal : IsLocalMinOn g (Icc 0 1) 0 := by
      filter_upwards [self_mem_nhdsWithin, hevent.filter_mono nhdsWithin_le_nhds]
        with t ht hball
      have hcomb : (1 - t) • x + t • y = x + t • d := by
        simp only [d]; module
      have hzc : x + t • d ∈ closure U := by
        rw [← hcomb]
        exact hUconv.closure hxc hy (sub_nonneg.2 ht.2) ht.1 (sub_add_cancel 1 t)
      have hconc := (constantConvexEnvelope_concaveOn φ hφ hUb hUconv 1).2
        hxc hy (sub_nonneg.2 ht.2) ht.1 (sub_add_cancel 1 t)
      rw [hcomb] at hconc
      simp only [smul_eq_mul] at hconc
      have hmono : G (v x + t * a) ≤ G (v (x + t • d)) :=
        hGmono (hmaps ht) (constantConvexEnvelope_mem_Icc φ hUb hVT hzc)
          (by simp only [a]; linarith)
      have hup := hle (x + t • d) hball
      simp only [g, zero_smul, add_zero, zero_mul]
      change ψ x - G (v x) ≤ _
      have : ψ x = G (v x) := heq
      linarith
    have hg : HasDerivWithinAt g (⟪gradient ψ x, d⟫_ℝ - k * a) (Icc 0 1) 0 := by
      have hp : HasDerivAt (fun t : ℝ => x + t • d) d 0 := by
        simpa only [zero_add, one_smul] using!
          ((hasDerivAt_const (0 : ℝ) x).add ((hasDerivAt_id (0 : ℝ)).smul_const d))
      have hψd := hψ.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 hp (by simp)
      have hgrad : (fderiv ℝ ψ x) d = ⟪gradient ψ x, d⟫_ℝ := by simp
      rw [hgrad] at hψd
      have haff : HasDerivAt (fun t : ℝ => v x + t * a) a 0 := by
        simpa only [one_mul] using ((hasDerivAt_id' (0 : ℝ)).mul_const a).const_add (v x)
      have hGc : HasDerivWithinAt (fun t => G (v x + t * a)) (k * a) (Icc 0 1) 0 :=
        HasDerivWithinAt.comp_of_eq 0 hGd haff.hasDerivWithinAt hmaps (by simp)
      exact hψd.hasDerivWithinAt.sub hGc
    have htan : (1 : ℝ) ∈ posTangentConeAt (Icc (0 : ℝ) 1) 0 := by
      simpa using (sub_mem_posTangentConeAt_of_segment_subset
        (show segment ℝ (0 : ℝ) 1 ⊆ Icc 0 1 by rw [segment_eq_Icc zero_le_one]))
    have hder := hlocal.hasFDerivWithinAt_nonneg hg.hasFDerivWithinAt htan
    simp only [ContinuousLinearMap.toSpanSingleton_apply, one_smul] at hder
    rw [real_inner_smul_left]
    have hka : a ≤ k⁻¹ * ⟪gradient ψ x, d⟫_ℝ := by
      rw [le_inv_mul_iff₀ hkpos]
      linarith
    simp only [a] at hka
    linarith
  have h1 := effHamiltonian_le_one_of_supporting φ hφ hUo hUb hUconv hx hq
  have hsplit : gradient ψ x = k • (k⁻¹ • gradient ψ x) := by
    rw [smul_smul, mul_inv_cancel₀ hkpos.ne', one_smul]
  rw [hsplit, φ.effHamiltonian_smul hkpos, hk, Real.sq_sqrt (hFpos _ ht₀).le]
  have := (hFpos _ ht₀).le
  nlinarith

include hφ hUo hUb hVT hFc hFpos hFM in
/-- Viscosity supersolution property of `G ∘ V`. -/
theorem levelEnvelope_supersolution_test {x : Plane} (hx : x ∈ U) {ψ : Plane → ℝ}
    (hψ : IsSmoothTestFunctionAt ψ x)
    (htouch : TouchesFromBelow ψ (fun y => levelPrimitive F (constantConvexEnvelope φ U 1 y)) x) :
    F (constantConvexEnvelope φ U 1 x) ≤ φ.effHamiltonian (gradient ψ x) := by
  set v := constantConvexEnvelope φ U 1 with hv
  set G := levelPrimitive F
  have ht₀ : v x ∈ Ioc 0 T := constantConvexEnvelope_mem_Ioc φ hφ hUo hUb hVT hx
  have hT : 0 ≤ T := ht₀.1.le.trans ht₀.2
  set k := Real.sqrt (F (v x)) with hk
  have hkpos : 0 < k := Real.sqrt_pos.2 (hFpos _ ht₀)
  have hGmono := levelPrimitive_monotoneOn hT hFc hFM
  obtain ⟨δ, hδ, hδU⟩ := Metric.mem_nhds_iff.mp (hUo.mem_nhds hx)
  have hball : closedBall x (δ / 2) ⊆ closure U :=
    (closedBall_subset_ball (by linarith)).trans (hδU.trans subset_closure)
  obtain ⟨p, hp, hvalue, -⟩ := exists_constantConvexEnvelope_minimizer φ hφ hUb
    (by linarith : 0 < δ / 2) hball 1
  have hHp : φ.effHamiltonian p = 1 := Real.sqrt_eq_one.1 hp
  have hp0 : p ≠ 0 := by
    rintro rfl
    have h2 := φ.effHamiltonian_smul (two_pos : (0 : ℝ) < 2) 0
    rw [smul_zero, hHp] at h2
    norm_num at h2
  set b := constantConvexSupport (closure U) p
  let g : Plane → ℝ := fun y => 1 * (b - ⟪p, y⟫_ℝ)
  have hgx : g x = v x := by
    show 1 * (b - ⟪p, x⟫_ℝ) = v x
    rw [hv, hvalue, Real.sqrt_one]
  have hgle : ∀ y ∈ closure U, v y ≤ g y := by
    intro y hy
    have h := constantConvexEnvelope_le φ hUb 1 hy (show 0 < φ.effHamiltonian p by linarith)
    rw [hp, Real.sqrt_one, div_one] at h
    exact h
  obtain ⟨r, hr, hle, heq⟩ := htouch
  set S : Set Plane := {y | g y ≤ T}
  have hlocal : IsLocalMinOn (fun y => G (g y) - ψ y) S x := by
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds x (lt_min hr (by linarith : 0 < δ / 2)))]
      with y hyS hyb
    have hyr : y ∈ closedBall x r := closedBall_subset_closedBall (min_le_left _ _) hyb
    have hyU : y ∈ closure U := hball (closedBall_subset_closedBall (min_le_right _ _) hyb)
    have hvy := constantConvexEnvelope_mem_Icc φ hUb hVT hyU
    have hgy := hgle y hyU
    have hmono : G (v y) ≤ G (g y) := hGmono hvy ⟨hvy.1.trans hgy, hyS⟩ hgy
    have hψy := hle y hyr
    change G (g x) - ψ x ≤ G (g y) - ψ y
    have : ψ x = G (v x) := heq
    rw [hgx]
    simp only at hψy
    linarith
  have hGd : HasDerivWithinAt G k (Iic T) (g x) := by
    rw [hgx]
    refine (levelPrimitive_hasDerivWithinAt hFc hFM ht₀).mono_of_mem_nhdsWithin ?_
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds ht₀.1)]
      with s hs hs0
    exact ⟨le_of_lt hs0, hs⟩
  have hgd := (hasGradientAt_support_affine 1 b p x).hasFDerivAt.hasFDerivWithinAt (s := S)
  have hcomp := hGd.comp_hasFDerivWithinAt x hgd (fun y hy => hy)
  have hψd := hψ.differentiableAt.hasGradientAt.hasFDerivAt.hasFDerivWithinAt (s := S)
  have hD := hcomp.sub hψd
  have hcone : ∀ d : Plane, 0 ≤ ⟪p, d⟫_ℝ → ⟪gradient ψ x + k • p, d⟫_ℝ ≤ 0 := by
    intro d hd
    have hseg : segment ℝ x (x + d) ⊆ S := by
      rw [segment_eq_image']
      rintro _ ⟨s, hs, rfl⟩
      simp only [S, g, mem_setOf_eq, add_sub_cancel_left, one_mul, inner_add_right,
        real_inner_smul_right]
      have hgx' : 1 * (b - ⟪p, x⟫_ℝ) = v x := hgx
      have : s * ⟪p, d⟫_ℝ ≥ 0 := mul_nonneg hs.1 hd
      linarith [ht₀.2]
    have htan := sub_mem_posTangentConeAt_of_segment_subset hseg
    rw [add_sub_cancel_left] at htan
    have hder := hlocal.hasFDerivWithinAt_nonneg hD htan
    simp only [sub_apply, smul_apply,
      InnerProductSpace.toDual_apply_apply, smul_eq_mul, inner_neg_left, inner_add_left,
      real_inner_smul_left, neg_smul, one_smul] at hder ⊢
    linarith
  obtain ⟨μ, hμ, hμeq⟩ := exists_nonpos_smul_of_inner_nonpos hp0 hcone
  have hgrad : gradient ψ x = -((k - μ) • p) := by
    rw [sub_smul, ← hμeq]
    abel
  rw [hgrad, φ.effHamiltonian_neg, φ.effHamiltonian_smul (by linarith), hHp, mul_one]
  have hkk : k ^ 2 = F (v x) := by rw [hk, Real.sq_sqrt (hFpos _ ht₀).le]
  nlinarith

include hφ hUo hUb hUne hUconv hcomp hVT hFc hFpos hFM in
/-- `G ∘ V` solves the Dirichlet problem `H̄(Dw) = F ∘ V` in `U`, `w = 0` on `∂U`. -/
theorem levelEnvelope_dirichlet :
    IsViscositySolutionDirichlet φ.effHamiltonian (fun x => F (constantConvexEnvelope φ U 1 x)) U
      (fun x => levelPrimitive F (constantConvexEnvelope φ U 1 x)) := by
  obtain ⟨x₀, hx₀⟩ := hUne
  have hT : 0 ≤ T := (constantConvexEnvelope_mem_Ioc φ hφ hUo hUb hVT hx₀).2.trans'
    (constantConvexEnvelope_mem_Ioc φ hφ hUo hUb hVT hx₀).1.le
  have hVc := constantConvexEnvelope_continuousOn_closure φ hφ hUo hUconv ⟨x₀, hx₀⟩ hUb hcomp
    one_pos
  have hcont : ContinuousOn (fun x => levelPrimitive F (constantConvexEnvelope φ U 1 x))
      (closure U) :=
    (levelPrimitive_continuousOn hT hFc hFM).comp hVc
      fun x hx => constantConvexEnvelope_mem_Icc φ hUb hVT hx
  refine ⟨hcont, ⟨hcont.mono subset_closure, ⟨(hcont.mono subset_closure).upperSemicontinuousOn,
    fun x hx ψ hψ ht => ?_⟩, ⟨(hcont.mono subset_closure).lowerSemicontinuousOn,
    fun x hx ψ hψ ht => ?_⟩⟩, fun x hx => ?_⟩
  · exact levelEnvelope_subsolution_test φ hφ hUo hUb hUconv hVT hFc hFpos hFM hx hψ ht
  · exact levelEnvelope_supersolution_test φ hφ hUo hUb hVT hFc hFpos hFM hx hψ ht
  · show levelPrimitive F (constantConvexEnvelope φ U 1 x) = 0
    rw [constantConvexEnvelope_eq_zero_on_frontier φ hUo hUconv ⟨x₀, hx₀⟩ hUb hcomp 1 hx,
      levelPrimitive_zero]

include hφ hUo hUb hUne hUconv hVT hFc hFM in
/-- The positive superlevel sets of `G ∘ V` in `Ū` are convex. -/
theorem levelEnvelope_superlevel_convex (t : ℝ) :
    Convex ℝ {x ∈ closure U | t ≤ levelPrimitive F (constantConvexEnvelope φ U 1 x)} := by
  obtain ⟨x₀, hx₀⟩ := hUne
  have hT : 0 ≤ T := (constantConvexEnvelope_mem_Ioc φ hφ hUo hUb hVT hx₀).2.trans'
    (constantConvexEnvelope_mem_Ioc φ hφ hUo hUb hVT hx₀).1.le
  have hGmono := levelPrimitive_monotoneOn hT hFc hFM
  intro x hx y hy a b ha hb hab
  have hz : a • x + b • y ∈ closure U := hUconv.closure hx.1 hy.1 ha hb hab
  refine ⟨hz, ?_⟩
  have hconc := (constantConvexEnvelope_concaveOn φ hφ hUb hUconv 1).2 hx.1 hy.1 ha hb hab
  simp only [smul_eq_mul] at hconc
  have hvx := constantConvexEnvelope_mem_Icc φ hUb hVT hx.1
  have hvy := constantConvexEnvelope_mem_Icc φ hUb hVT hy.1
  have hvz := constantConvexEnvelope_mem_Icc φ hUb hVT hz
  set vx := constantConvexEnvelope φ U 1 x
  set vy := constantConvexEnvelope φ U 1 y
  set vz := constantConvexEnvelope φ U 1 (a • x + b • y)
  have hcz : a * vx + b * vy ≤ vz := hconc
  have ex : vx = a * vx + b * vx := by rw [← add_mul, hab, one_mul]
  have ey : vy = a * vy + b * vy := by rw [← add_mul, hab, one_mul]
  rcases le_total vx vy with h | h
  · have : vx ≤ vz := by
      have := mul_le_mul_of_nonneg_left h hb
      linarith
    exact hx.2.trans (hGmono hvx hvz this)
  · have : vy ≤ vz := by
      have := mul_le_mul_of_nonneg_left h ha
      linarith
    exact hy.2.trans (hGmono hvy hvz this)

end Level

end ParetoPeeling
