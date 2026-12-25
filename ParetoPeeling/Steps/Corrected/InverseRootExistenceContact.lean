import ParetoPeeling.Steps.Corrected.InverseRootExistenceMajorant
import ParetoPeeling.Steps.Corrected.InverseRootExistenceSoftMin

/-! # The quasiconcave majorant of a subsolution is a subsolution

The contact claim of Theorem R, in its two-point form:
if `f^{-1/2}` is convex on the convex domain `U` and `H` is continuous and positively
two-homogeneous, the two-point quasiconcave majorant of a continuous positive subsolution of
`H(Dw) ≤ f` is again a subsolution. At an upper contact of the majorant, a maximizing representation
`z₀ = λ x₀ + (1 - λ) y₀` is perturbed by the soft minimum; the coordinate bounds (R9) add up to
`√H(p) (λ f(x₀)^{-1/2} + (1 - λ) f(y₀)^{-1/2}) ≤ 1` in the limit, and convexity of `f^{-1/2}` gives
`H(p) ≤ f(z₀)`. The limit is taken by contradiction, through the continuity of the left side.
-/

open scoped ContDiff Topology
open Filter Set Metric

namespace ParetoPeeling

namespace InverseRootExistence

lemma sqrt_smul_of_homogeneous {H : Plane → ℝ}
    (hH : ∀ t : ℝ, 0 < t → ∀ ξ, H (t • ξ) = t ^ 2 * H ξ) (hH0 : H 0 = 0) {t : ℝ} (ht : 0 ≤ t)
    (ξ : Plane) : Real.sqrt (H (t • ξ)) = t * Real.sqrt (H ξ) := by
  rcases ht.eq_or_lt with rfl | ht
  · simp [hH0]
  · rw [hH t ht, Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht.le]

/-- The inverse square root `f^{-1/2}` of the density. -/
noncomputable def invRoot (f : Plane → ℝ) (x : Plane) : ℝ := (Real.sqrt (f x))⁻¹

/-- **Envelope lemma** (two-point form of the Claim in §1 of the source). -/
theorem majorant_subsolution {H f : Plane → ℝ} {U : Set Plane} {w : Plane → ℝ} {M : ℝ}
    (hUo : IsOpen U) (hUb : Bornology.IsBounded U) (hUc : Convex ℝ U)
    (hHc : Continuous H) (hH : ∀ t : ℝ, 0 < t → ∀ ξ, H (t • ξ) = t ^ 2 * H ξ) (hH0 : H 0 = 0)
    (hfpos : ∀ x ∈ U, 0 < f x) (hfc : ContinuousOn f U)
    (hg : ConvexOn ℝ U fun x => (Real.sqrt (f x))⁻¹)
    (hwc : Continuous w) (hwM : ∀ x, w x ≤ M) (hw0 : ∀ x, 0 ≤ w x) (hwU : ∀ x ∉ U, w x = 0)
    (hwpos : ∀ x ∈ U, 0 < w x) (hwsub : IsViscositySubsolution H f U w) :
    IsViscositySubsolution H f U (quasiconcaveMajorant w (closure U)) := by
  have hK : IsCompact (closure U) := hUb.isCompact_closure
  have hKc : Convex ℝ (closure U) := hUc.closure
  have hUK : U ⊆ closure U := subset_closure
  refine ⟨(upperSemicontinuous_majorant hK hKc hwc hwM hw0).upperSemicontinuousOn _, ?_⟩
  rintro z₀ hz₀ ψ hψ ⟨r₀, hr₀, hle, heq⟩
  obtain ⟨V, hV, hψV⟩ := id hψ
  -- a maximizing representation `z₀ = λ x₀ + (1 - λ) y₀`
  obtain ⟨⟨x₀, y₀, lam⟩, hc, hbc, hpc⟩ := majorant_attained hK hwc (hUK hz₀)
  simp only [barycenter] at hbc
  simp only [pairMin] at hpc
  obtain ⟨-, -, hlam0, hlam1⟩ := hc
  have hlam1' : 0 ≤ 1 - lam := sub_nonneg.2 hlam1
  have ht : 0 < quasiconcaveMajorant w (closure U) z₀ :=
    (hwpos z₀ hz₀).trans_le (le_majorant hwM (hUK hz₀))
  have hmx : quasiconcaveMajorant w (closure U) z₀ ≤ w x₀ := by
    rw [← hpc]; exact min_le_left _ _
  have hmy : quasiconcaveMajorant w (closure U) z₀ ≤ w y₀ := by
    rw [← hpc]; exact min_le_right _ _
  have hx₀ : x₀ ∈ U := by
    by_contra h; rw [hwU _ h] at hmx; linarith
  have hy₀ : y₀ ∈ U := by
    by_contra h; rw [hwU _ h] at hmy; linarith
  by_contra hlt
  push Not at hlt
  have hsg : ∀ x ∈ U, Real.sqrt (f x) * invRoot f x = 1 := fun x hx =>
    mul_inv_cancel₀ (Real.sqrt_pos.2 (hfpos x hx)).ne'
  have hg0 : ∀ x, 0 ≤ invRoot f x := fun x => inv_nonneg.2 (Real.sqrt_nonneg _)
  -- the strict inequality at the representation
  have hconvg : invRoot f z₀ ≤ lam * invRoot f x₀ + (1 - lam) * invRoot f y₀ := by
    have := hg.2 hx₀ hy₀ hlam0 hlam1' (add_sub_cancel _ _)
    rw [hbc] at this
    simpa only [smul_eq_mul, invRoot] using this
  have hfz := hfpos z₀ hz₀
  have hsq : Real.sqrt (f z₀) < Real.sqrt (H (gradient ψ z₀)) := Real.sqrt_lt_sqrt hfz.le hlt
  have hgz : 1 < Real.sqrt (H (gradient ψ z₀)) * invRoot f z₀ := by
    have h1 := hsg z₀ hz₀
    have h2 : Real.sqrt (f z₀) * invRoot f z₀ < Real.sqrt (H (gradient ψ z₀)) * invRoot f z₀ :=
      mul_lt_mul_of_pos_right hsq (inv_pos.2 (Real.sqrt_pos.2 hfz))
    linarith
  have hΘ0 : 1 < Real.sqrt (H (lam • gradient ψ z₀)) * invRoot f x₀ +
      Real.sqrt (H ((1 - lam) • gradient ψ z₀)) * invRoot f y₀ := by
    rw [sqrt_smul_of_homogeneous hH hH0 hlam0, sqrt_smul_of_homogeneous hH hH0 hlam1']
    have h1 := mul_le_mul_of_nonneg_left hconvg (Real.sqrt_nonneg (H (gradient ψ z₀)))
    have h2 : Real.sqrt (H (gradient ψ z₀)) * (lam * invRoot f x₀ + (1 - lam) * invRoot f y₀) =
        lam * Real.sqrt (H (gradient ψ z₀)) * invRoot f x₀ +
          (1 - lam) * Real.sqrt (H (gradient ψ z₀)) * invRoot f y₀ := by ring
    linarith
  -- continuity of the left side of (R10) at `(x₀, y₀)`
  obtain ⟨Θ, hΘdef⟩ : ∃ Θ : Plane × Plane → ℝ, Θ = fun q =>
      Real.sqrt (H (lam • gradient ψ (lam • q.1 + (1 - lam) • q.2) + (2 : ℝ) • (q.1 - x₀))) *
        invRoot f q.1 +
      Real.sqrt (H ((1 - lam) • gradient ψ (lam • q.1 + (1 - lam) • q.2) + (2 : ℝ) • (q.2 - y₀))) *
        invRoot f q.2 := ⟨_, rfl⟩
  have hgc : ∀ x ∈ U, ContinuousAt (invRoot f) x := fun x hx =>
    (Real.continuous_sqrt.continuousAt.comp (hfc.continuousAt (hUo.mem_nhds hx))).inv₀
      (Real.sqrt_pos.2 (hfpos x hx)).ne'
  have hgradc : ContinuousAt (fun q : Plane × Plane => gradient ψ (lam • q.1 + (1 - lam) • q.2))
      (x₀, y₀) :=
    ContinuousAt.comp_of_eq (g := gradient ψ) (continuousAt_gradient_of_smooth hψ)
      (by fun_prop) hbc
  have hΘc : ContinuousAt Θ (x₀, y₀) := by
    have hx : ContinuousAt (fun q : Plane × Plane => invRoot f q.1) (x₀, y₀) := by
      have := (hgc x₀ hx₀).comp (continuousAt_fst (p := (x₀, y₀)))
      exact this
    have hy : ContinuousAt (fun q : Plane × Plane => invRoot f q.2) (x₀, y₀) := by
      have := (hgc y₀ hy₀).comp (continuousAt_snd (p := (x₀, y₀)))
      exact this
    rw [hΘdef]
    refine ContinuousAt.add (ContinuousAt.mul ?_ hx) (ContinuousAt.mul ?_ hy)
    · exact Real.continuous_sqrt.continuousAt.comp (hHc.continuousAt.comp
        ((hgradc.const_smul lam).add (by fun_prop : Continuous fun q : Plane × Plane =>
          (2 : ℝ) • (q.1 - x₀)).continuousAt))
    · exact Real.continuous_sqrt.continuousAt.comp (hHc.continuousAt.comp
        ((hgradc.const_smul (1 - lam)).add (by fun_prop : Continuous fun q : Plane × Plane =>
          (2 : ℝ) • (q.2 - y₀)).continuousAt))
  have hΘx₀ : Θ (x₀, y₀) = Real.sqrt (H (lam • gradient ψ z₀)) * invRoot f x₀ +
      Real.sqrt (H ((1 - lam) • gradient ψ z₀)) * invRoot f y₀ := by
    simp only [hΘdef, hbc, sub_self, smul_zero, add_zero]
  have hΘ0' : 1 < Θ (x₀, y₀) := by rw [hΘx₀]; exact hΘ0
  obtain ⟨ε₁, hε₁, hε₁sub⟩ := Metric.mem_nhds_iff.1 (hΘc.eventually (lt_mem_nhds hΘ0'))
  -- radii
  obtain ⟨εx, hεx, hεxU⟩ := Metric.mem_nhds_iff.1 (hUo.mem_nhds hx₀)
  obtain ⟨εy, hεy, hεyU⟩ := Metric.mem_nhds_iff.1 (hUo.mem_nhds hy₀)
  obtain ⟨εz, hεz, hεzV⟩ := Metric.mem_nhds_iff.1 (interior_mem_nhds.2 hV)
  obtain ⟨ρ, hρdef⟩ : ∃ ρ : ℝ, ρ = min (min (εx / 2) (εy / 2)) (min (min (εz / 2) r₀) ε₁) :=
    ⟨_, rfl⟩
  have hρ : 0 < ρ := by
    rw [hρdef]
    exact lt_min (lt_min (half_pos hεx) (half_pos hεy)) (lt_min (lt_min (half_pos hεz) hr₀) hε₁)
  have hρx : ρ < εx := by
    rw [hρdef]; exact ((min_le_left _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hεx)
  have hρy : ρ < εy := by
    rw [hρdef]; exact ((min_le_left _ _).trans (min_le_right _ _)).trans_lt (half_lt_self hεy)
  have hρz : ρ < εz := by
    rw [hρdef]
    exact (((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_left _ _)).trans_lt
      (half_lt_self hεz)
  have hρr : ρ ≤ r₀ := by
    rw [hρdef]; exact ((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_right _ _)
  have hρ1 : ρ ≤ ε₁ := by
    rw [hρdef]; exact (min_le_right _ _).trans (min_le_right _ _)
  have hBx : closedBall x₀ ρ ⊆ U := (closedBall_subset_ball hρx).trans hεxU
  have hBy : closedBall y₀ ρ ⊆ U := (closedBall_subset_ball hρy).trans hεyU
  have hBz : closedBall z₀ ρ ⊆ interior V := (closedBall_subset_ball hρz).trans hεzV
  have hbd : ∀ x y, dist x x₀ ≤ ρ → dist y y₀ ≤ ρ → dist (lam • x + (1 - lam) • y) z₀ ≤ ρ := by
    intro x y hx hy
    rw [dist_eq_norm] at hx hy ⊢
    have e : lam • x + (1 - lam) • y - z₀ = lam • (x - x₀) + (1 - lam) • (y - y₀) := by
      rw [← hbc]; module
    rw [e]
    calc ‖lam • (x - x₀) + (1 - lam) • (y - y₀)‖
        ≤ ‖lam • (x - x₀)‖ + ‖(1 - lam) • (y - y₀)‖ := norm_add_le _ _
      _ = lam * ‖x - x₀‖ + (1 - lam) * ‖y - y₀‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg hlam0, Real.norm_of_nonneg hlam1']
      _ ≤ lam * ρ + (1 - lam) * ρ :=
        add_le_add (mul_le_mul_of_nonneg_left hx hlam0) (mul_le_mul_of_nonneg_left hy hlam1')
      _ = ρ := by ring
  -- the soft-minimum penalization
  obtain ⟨β, hβdef⟩ : ∃ β : ℝ, β = 8 / ρ ^ 2 := ⟨_, rfl⟩
  have hβ : 0 < β := by rw [hβdef]; positivity
  have hlog : Real.log 2 / β ≤ ρ ^ 2 / 8 := by
    have h1 : ρ ^ 2 / 8 * β = 1 := by rw [hβdef]; field_simp
    rw [div_le_iff₀ hβ, h1]
    linarith [Real.log_le_sub_one_of_pos (two_pos : (0 : ℝ) < 2)]
  obtain ⟨G, hGdef⟩ : ∃ G : Plane × Plane → ℝ, G = fun q => softMin β (w q.1) (w q.2) -
      ψ (lam • q.1 + (1 - lam) • q.2) - ‖q.1 - x₀‖ ^ 2 - ‖q.2 - y₀‖ ^ 2 := ⟨_, rfl⟩
  have hPc : IsCompact (closedBall x₀ ρ ×ˢ closedBall y₀ ρ) :=
    (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  have hPne : (closedBall x₀ ρ ×ˢ closedBall y₀ ρ).Nonempty :=
    ⟨(x₀, y₀), mem_closedBall_self hρ.le, mem_closedBall_self hρ.le⟩
  have hψc : ContinuousOn ψ (closedBall z₀ ρ) :=
    hψV.continuousOn.mono fun z hz => interior_subset (hBz hz)
  have hGc : ContinuousOn G (closedBall x₀ ρ ×ˢ closedBall y₀ ρ) := by
    have h1 : Continuous fun q : Plane × Plane => softMin β (w q.1) (w q.2) :=
      continuous_softMin.comp ((hwc.comp continuous_fst).prodMk (hwc.comp continuous_snd))
    have h2 : ContinuousOn (fun q : Plane × Plane => ψ (lam • q.1 + (1 - lam) • q.2))
        (closedBall x₀ ρ ×ˢ closedBall y₀ ρ) :=
      hψc.comp (by fun_prop : Continuous fun q : Plane × Plane =>
        lam • q.1 + (1 - lam) • q.2).continuousOn
        (fun q hq => mem_closedBall.2 (hbd q.1 q.2 hq.1 hq.2))
    rw [hGdef]
    exact ((h1.continuousOn.sub h2).sub (by fun_prop : Continuous fun q : Plane × Plane =>
      ‖q.1 - x₀‖ ^ 2).continuousOn).sub (by fun_prop : Continuous fun q : Plane × Plane =>
      ‖q.2 - y₀‖ ^ 2).continuousOn
  obtain ⟨⟨xb, yb⟩, hbP, hbmax⟩ := hPc.exists_isMaxOn hPne hGc
  have hxbρ : xb ∈ closedBall x₀ ρ := hbP.1
  have hybρ : yb ∈ closedBall y₀ ρ := hbP.2
  have hGmax : ∀ x y, x ∈ closedBall x₀ ρ → y ∈ closedBall y₀ ρ → G (x, y) ≤ G (xb, yb) :=
    fun x y hx hy => hbmax (show (x, y) ∈ closedBall x₀ ρ ×ˢ closedBall y₀ ρ from ⟨hx, hy⟩)
  -- the maximizers are close to `(x₀, y₀)` (eq. (R8))
  have hlow : -(Real.log 2 / β) ≤ G (x₀, y₀) := by
    have h1 := min_sub_le_softMin hβ (w x₀) (w y₀)
    rw [hGdef]
    simp only [hbc, sub_self, norm_zero, sq, mul_zero, sub_zero]
    linarith
  have hup : G (xb, yb) ≤ -(‖xb - x₀‖ ^ 2 + ‖yb - y₀‖ ^ 2) := by
    have hc' : ((xb, yb, lam) : Plane × Plane × ℝ) ∈ pairConfigs (closure U) :=
      ⟨hUK (hBx hxbρ), hUK (hBy hybρ), hlam0, hlam1⟩
    have h1 := pairMin_le_majorant hwM hc'
    simp only [pairMin, barycenter] at h1
    have h2 := hle _ (closedBall_subset_closedBall hρr (mem_closedBall.2
      (hbd xb yb hxbρ hybρ)))
    have h3 := softMin_le_min hβ (w xb) (w yb)
    rw [hGdef]
    simp only
    linarith
  have hsum : ‖xb - x₀‖ ^ 2 + ‖yb - y₀‖ ^ 2 ≤ ρ ^ 2 / 8 := by
    have := hGmax x₀ y₀ (mem_closedBall_self hρ.le) (mem_closedBall_self hρ.le)
    linarith
  have hρ2 : 0 < ρ ^ 2 := by positivity
  have hρsq : ρ / 2 * (ρ / 2) = ρ ^ 2 / 4 := by ring
  have hxb : ‖xb - x₀‖ < ρ / 2 := by
    by_contra h
    push Not at h
    have h1 := mul_le_mul h h (by positivity) (norm_nonneg _)
    have h2 : ‖xb - x₀‖ * ‖xb - x₀‖ = ‖xb - x₀‖ ^ 2 := by ring
    linarith [sq_nonneg ‖yb - y₀‖]
  have hyb : ‖yb - y₀‖ < ρ / 2 := by
    by_contra h
    push Not at h
    have h1 := mul_le_mul h h (by positivity) (norm_nonneg _)
    have h2 : ‖yb - y₀‖ * ‖yb - y₀‖ = ‖yb - y₀‖ ^ 2 := by ring
    linarith [sq_nonneg ‖xb - x₀‖]
  have hxbU : xb ∈ U := hBx hxbρ
  have hybU : yb ∈ U := hBy hybρ
  have hbarV : lam • xb + (1 - lam) • yb ∈ interior V := hBz (mem_closedBall.2
    (hbd xb yb hxbρ hybρ))
  have hball : ∀ {a a₀ : Plane}, ‖a - a₀‖ < ρ / 2 → ∀ x ∈ closedBall a (ρ / 2),
      x ∈ closedBall a₀ ρ := by
    intro a a₀ ha x hx
    rw [mem_closedBall] at hx ⊢
    have := dist_triangle x a a₀
    rw [dist_eq_norm a a₀] at this
    linarith
  -- the coordinate bounds (R9)
  have hX := coordinate_bound hwsub hH hβ (lam := lam) (x₀ := x₀) (y := yb) hxbU hψV hbarV
    (half_pos hρ) (fun x hx => by
      have := hGmax x yb (hball hxb x hx) hybρ
      rw [hGdef] at this
      simp only at this
      linarith)
  have e1 : ∀ y, (1 - lam) • y + (1 - (1 - lam)) • xb = lam • xb + (1 - lam) • y := fun y => by
    rw [sub_sub_cancel, add_comm]
  have hY := coordinate_bound hwsub hH hβ (lam := 1 - lam) (x₀ := y₀) (y := xb) hybU hψV
    (by rw [e1]; exact hbarV) (half_pos hρ) (fun y hy => by
      have := hGmax xb y hxbρ (hball hyb y hy)
      rw [hGdef] at this
      simp only at this
      rw [e1, e1, softMin_comm (w y), softMin_comm (w yb)]
      linarith)
  rw [e1] at hY
  -- adding up contradicts the continuity bound
  have hΘb : 1 < Θ (xb, yb) := by
    apply hε₁sub
    rw [mem_ball, Prod.dist_eq, max_lt_iff, dist_eq_norm, dist_eq_norm]
    exact ⟨lt_of_lt_of_le hxb (by linarith), lt_of_lt_of_le hyb (by linarith)⟩
  rw [hΘdef] at hΘb
  simp only at hΘb
  have k1 := mul_le_mul_of_nonneg_right hX (hg0 xb)
  have k2 := mul_le_mul_of_nonneg_right hY (hg0 yb)
  rw [mul_assoc, hsg xb hxbU] at k1
  rw [mul_assoc, hsg yb hybU] at k2
  have k3 := softWeight_add (β := β) (w xb) (w yb)
  linarith

end InverseRootExistence

end ParetoPeeling
