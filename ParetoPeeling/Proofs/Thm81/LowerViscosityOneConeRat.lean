import ParetoPeeling.Proofs.Thm81.LowerViscosityOneConeEventual
import ParetoPeeling.Proofs.Thm81.LowerViscosityOneConeBounds
import ParetoPeeling.Proofs.Thm81.LowerViscosityOneConeNorm
import ParetoPeeling.Proofs.Thm81.LowerViscosityOneConeLocal
import ParetoPeeling.Proofs.Thm81.LowerViscosityOneConeReflect
import ParetoPeeling.Steps.Thm81.MovingIntervalHomog
import ParetoPeeling.Steps.Thm81.RelaxedRecovery

/-! # The one-active-cone chain inequality at a rational direction (A1)

For a rational direction `q` in the interior of the active cone `K`, the chain inequality
`g_K(q) ≤ -⟪∇ψ(x0), q⟫` holds. The proof chooses rational scales and bases, applies the eventual
limit `oneCone_eventual_limit` along a recovering sequence, and uses the continuity of the shape to
pass from the moving interval to `q`. -/

open Set Filter Topology Metric
open scoped InnerProductSpace

namespace ParetoPeeling.HigherDim

/-- The chain inequality in a rational direction, up to any positive error. -/
theorem oneCone_rat_bound {d : ℕ} (hd : 2 ≤ d) {g : (Fin d × Bool) → Space d → ℝ}
    (hg : HasNormalizedConeShapes g) (active : Fin d × Bool)
    {U : Set (Space d)} (hU : IsOpen U)
    {X : ℕ → Set (Space d)} (hfinX : ∀ n : ℕ, 1 ≤ n → (X n).Finite)
    (hstrictX : ∀ n : ℕ, 1 ≤ n → ∀ x ∈ X n, ∀ z ∈ X n, x ≠ z →
      ConeLE (linfCone active.1 active.2) x z → z - x ∈ interior (linfCone active.1 active.2))
    (hMI : ∀ (rQ ra : Fin d → ℚ) (M : ℕ), ratPoint rQ ∈ interior (linfCone active.1 active.2) →
      (∀ z ∈ coneInterval (linfCone active.1 active.2) (ratPoint rQ), ratPoint ra + z ∈ U) →
      ∀ᶠ n : ℕ in atTop, |(n : ℝ) ^ (-(1 / (d : ℝ))) *
        ((coneLongestChain (linfCone active.1 active.2)
          (X n ∩ {w | w - ratPoint ra ∈ coneInterval (linfCone active.1 active.2) (ratPoint rQ)})).toNat
          : ℝ) - g active (ratPoint rQ)| ≤ 1 / ((M : ℝ) + 1))
    {x0 : Space d} (hx0 : x0 ∈ U)
    {ψ : Space d → ℝ} (hψ : IsSmoothTestFunctionAt ψ x0)
    {c : Space d → ℝ}
    (hc : ∀ x, (c x : EReal) = lowerHalfRelaxedLimit (fun n => rescaledHeight linfNorm n (X n)) x)
    (hψx0 : ψ x0 = c x0) (hc0 : 0 < ψ x0)
    {rt : ℝ} (hrt : 0 < rt) (htouch : ∀ y ∈ closedBall x0 rt, ψ y ≤ c y)
    (hp : ∀ w ∈ linfCone active.1 active.2, ⟪gradient ψ x0, w⟫_ℝ ≤ 0)
    (hunique : ∀ ks : Fin d × Bool, ks ≠ active →
      ¬ ∀ q ∈ linfCone ks.1 ks.2, ⟪gradient ψ x0, q⟫_ℝ ≤ 0)
    (hocc : ∀ B : Set (Space d), IsOpen B → B.Nonempty → B ⊆ U →
      ∀ᶠ n in atTop, (X n ∩ B).Nonempty)
    {rq : Fin d → ℚ} (hq : ratPoint rq ∈ interior (linfCone active.1 active.2))
    {θ : ℝ} (hθ : 0 < θ) :
    g active (ratPoint rq) ≤ -⟪gradient ψ x0, ratPoint rq⟫_ℝ + θ := by
  classical
  have hd0 : 0 < d := by omega
  -- a rational interior direction `e` with a cone ball about it
  obtain ⟨re, hre⟩ := exists_ratPoint_mem_of_isOpen isOpen_interior
    (linfCone_interior_nonempty active.1 active.2).some_mem
  obtain ⟨ρe, hρe, hballE⟩ := Metric.isOpen_iff.1 isOpen_interior (ratPoint re) hre
  have hball : Metric.ball (ratPoint re) ρe ⊆ linfCone active.1 active.2 :=
    hballE.trans interior_subset
  have heK : ratPoint re ∈ linfCone active.1 active.2 := interior_subset hre
  -- local data at the contact point
  obtain ⟨r0, hr0, hK0U, ρ, hρ, N, hNo, hxN, hwE, huE, hTE⟩ :=
    oneCone_local_data active hU hx0 hψ hc hrt htouch hunique hocc
  obtain ⟨rN, hrN, hNball⟩ := Metric.isOpen_iff.1 hNo x0 hxN
  have hN : ∀ w : Space d, ‖w - x0‖ < rN → w ∈ N :=
    fun w hw => hNball (by rw [mem_ball, dist_eq_norm]; exact hw)
  -- the recovering sequence at the contact point
  have hm : lowerHalfRelaxedLimit (fun n => rescaledHeight linfNorm n (X n)) x0 =
      ((ψ x0 : ℝ) : EReal) := by
    rw [hψx0]
    exact (hc x0).symm
  obtain ⟨kk, yy, hkk, hyy, hu⟩ :=
    lowerHalfRelaxedLimit_exists_recovery (u := fun n => rescaledHeight linfNorm n (X n)) hm
  -- constants
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = ‖gradient ψ x0‖ := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = ‖ratPoint re‖ := ⟨_, rfl⟩
  obtain ⟨Nq, hNq⟩ : ∃ Nq : ℝ, Nq = ‖ratPoint rq‖ := ⟨_, rfl⟩
  obtain ⟨sd, hsd⟩ : ∃ sd : ℝ, sd = Real.sqrt (d : ℝ) := ⟨_, rfl⟩
  obtain ⟨Gq, hGq⟩ : ∃ Gq : ℝ, Gq = g active (ratPoint rq) := ⟨_, rfl⟩
  have hP0 : 0 ≤ P := by rw [hP]; exact norm_nonneg _
  have hE0 : 0 ≤ E := by rw [hE]; exact norm_nonneg _
  have hNq0 : 0 ≤ Nq := by rw [hNq]; exact norm_nonneg _
  have hsd0 : 0 ≤ sd := by rw [hsd]; exact Real.sqrt_nonneg _
  have hGq0 : 0 < Gq := by rw [hGq]; exact (hg active).2.2.1 _ hq
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : ℝ, Λ = 1 + E + sd * Nq := ⟨_, rfl⟩
  obtain ⟨Γ, hΓ⟩ : ∃ Γ : ℝ, Γ = ρe / 2 + 2 * E + sd * Nq + 3 * sd * E := ⟨_, rfl⟩
  have hsdNq : 0 ≤ sd * Nq := mul_nonneg hsd0 hNq0
  have hsdE : 0 ≤ sd * E := mul_nonneg hsd0 hE0
  have hΛ1 : 0 ≤ Λ := by rw [hΛ]; linarith only [hE0, hsdNq]
  have hΓ0 : 0 ≤ Γ := by rw [hΓ]; linarith only [hρe, hE0, hsdNq, hsdE]
  obtain ⟨Ycap, hYcap⟩ : ∃ Y : ℝ, Y = P * (Nq + 1 + E) + 2 * Gq + 2 := ⟨_, rfl⟩
  have hPNq : 0 ≤ P * (Nq + 1 + E) := mul_nonneg hP0 (by linarith only [hNq0, hE0])
  have hYcap2 : 2 ≤ Ycap := by rw [hYcap]; linarith only [hPNq, hGq0]
  obtain ⟨Kc, hKc⟩ : ∃ Kc : ℝ, Kc = Ycap + Λ + Γ := ⟨_, rfl⟩
  have hKc0 : 0 < Kc := by rw [hKc]; linarith only [hYcap2, hΛ1, hΓ0]
  have hΛKc : Λ ≤ Kc := by rw [hKc]; linarith only [hYcap2, hΓ0]
  have hΓKc : Γ ≤ Kc := by rw [hKc]; linarith only [hYcap2, hΛ1]
  have hYKc : Ycap ≤ Kc := by rw [hKc]; linarith only [hΛ1, hΓ0]
  -- the interior-direction shift `η` and the Taylor radius `rT`
  obtain ⟨θ', hθ'⟩ : ∃ θ' : ℝ, θ' = min θ 1 := ⟨_, rfl⟩
  have hθ'0 : 0 < θ' := by rw [hθ']; exact lt_min hθ one_pos
  have hθ'θ : θ' ≤ θ := by rw [hθ']; exact min_le_left _ _
  have hθ'1 : θ' ≤ 1 := by rw [hθ']; exact min_le_right _ _
  obtain ⟨η, hηdef⟩ : ∃ η : ℝ, η = θ' / (8 * (Λ + 1)) := ⟨_, rfl⟩
  have hη0 : 0 < η := by rw [hηdef]; exact div_pos hθ'0 (by linarith only [hΛ1])
  have hηΛ : η * Λ ≤ θ' / 8 := by
    rw [hηdef, div_mul_eq_mul_div, div_le_div_iff₀ (by linarith only [hΛ1]) (by norm_num)]
    linarith only [hθ'0]
  obtain ⟨rT, hrT, hTaylor⟩ := hTE η hη0
  -- the scale `ζ`, rational and small
  obtain ⟨Mbig, hMbig⟩ : ∃ M : ℝ, M = min (min (min rT rN) r0) (min (ρ / 4) (c x0 / 2)) :=
    ⟨_, rfl⟩
  have hMbig0 : 0 < Mbig := by
    rw [hMbig]
    refine lt_min (lt_min (lt_min hrT hrN) hr0) (lt_min (by linarith only [hρ]) ?_)
    have : 0 < c x0 := hψx0 ▸ hc0
    linarith only [this]
  obtain ⟨ζq, hζq0, hζqZ⟩ := exists_rat_btwn (show (0 : ℝ) < Mbig / Kc from div_pos hMbig0 hKc0)
  obtain ⟨ζ, hζ⟩ : ∃ ζ : ℝ, ζ = (ζq : ℝ) := ⟨_, rfl⟩
  have hζpos : 0 < ζ := by rw [hζ]; exact_mod_cast hζq0
  have hζK : ζ * Kc < Mbig := by rw [hζ]; exact (lt_div_iff₀ hKc0).1 hζqZ
  have hMrT : Mbig ≤ rT := by
    rw [hMbig]; exact (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hMrN : Mbig ≤ rN := by
    rw [hMbig]; exact (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hMr0 : Mbig ≤ r0 := by
    rw [hMbig]; exact (min_le_left _ _).trans (min_le_right _ _)
  have hMρ : Mbig ≤ ρ / 4 := by
    rw [hMbig]; exact (min_le_right _ _).trans (min_le_left _ _)
  have hMC0 : Mbig ≤ c x0 / 2 := by
    rw [hMbig]; exact (min_le_right _ _).trans (min_le_right _ _)
  have hζΛ : ζ * Λ < rT := by
    have := mul_le_mul_of_nonneg_left hΛKc hζpos.le
    linarith only [this, hζK, hMrT]
  have hζΛN : ζ * Λ < rN := by
    have := mul_le_mul_of_nonneg_left hΛKc hζpos.le
    linarith only [this, hζK, hMrN]
  have hζΛr0 : ζ * Λ < r0 := by
    have := mul_le_mul_of_nonneg_left hΛKc hζpos.le
    linarith only [this, hζK, hMr0]
  have hζΓ : ζ * Γ < r0 := by
    have := mul_le_mul_of_nonneg_left hΓKc hζpos.le
    linarith only [this, hζK, hMr0]
  have hζY : ζ * Ycap < ρ / 4 := by
    have := mul_le_mul_of_nonneg_left hYKc hζpos.le
    linarith only [this, hζK, hMρ]
  have hζY' : ζ * (P * (Nq + 1 + E)) + 2 * ζ < c x0 / 2 := by
    have e1 : ζ * Ycap = ζ * (P * (Nq + 1 + E)) + 2 * (ζ * Gq) + 2 * ζ := by
      rw [hYcap]; ring
    have e2 : 0 ≤ ζ * Gq := mul_nonneg hζpos.le hGq0.le
    have e4 : ζ * Ycap ≤ ζ * Kc := mul_le_mul_of_nonneg_left hYKc hζpos.le
    linarith only [e1, e2, e4, hζK, hMC0]
  -- the base point of the moving interval and the shape at `ζ q`
  have hQ0int : ζ • ratPoint rq ∈ interior (linfCone active.1 active.2) := by
    rw [hζ]
    exact linfCone_interior_smul hq (by exact_mod_cast hζq0)
  have hQnorm : ‖ζ • ratPoint rq‖ = ζ * Nq := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hζpos, hNq]
  have hgc : ContinuousAt (g active) (ζ • ratPoint rq) :=
    (hg active).2.1.continuousAt (mem_interior_iff_mem_nhds.1 hQ0int)
  have hgζ : g active (ζ • ratPoint rq) = ζ * Gq := by
    rw [hGq]
    exact isConeChainShape_smul (hg active).1 hq hζpos
  obtain ⟨rI, hrI, hballI⟩ := Metric.isOpen_iff.1 isOpen_interior (ζ • ratPoint rq) hQ0int
  obtain ⟨εc, hεc⟩ : ∃ εc : ℝ, εc = ζ * min (θ' / 8) (Gq / 4) := ⟨_, rfl⟩
  have hεc0 : 0 < εc := by
    rw [hεc]; exact mul_pos hζpos (lt_min (by linarith only [hθ'0]) (by linarith only [hGq0]))
  obtain ⟨δg, hδg, hδgball⟩ := Metric.continuousAt_iff.1 hgc εc hεc0
  have hεc1 : εc ≤ ζ * θ' / 8 := by
    have h1 := mul_le_mul_of_nonneg_left (min_le_left (θ' / 8) (Gq / 4)) hζpos.le
    rw [hεc]
    have h2 : ζ * (θ' / 8) = ζ * θ' / 8 := by ring
    linarith only [h1, h2]
  have hεc2 : εc ≤ ζ * Gq / 4 := by
    have h1 := mul_le_mul_of_nonneg_left (min_le_right (θ' / 8) (Gq / 4)) hζpos.le
    rw [hεc]
    have h2 : ζ * (Gq / 4) = ζ * Gq / 4 := by ring
    linarith only [h1, h2]
  -- the shift μ, rational and small
  obtain ⟨Mμ, hMμ⟩ : ∃ M : ℝ, M = min ζ (min (ζ * θ' / (8 * (P * E + 1)))
      (min (δg / (3 * E + 1)) (rI / (3 * E + 1)))) := ⟨_, rfl⟩
  have hPE1 : 0 < 8 * (P * E + 1) := by linarith only [mul_nonneg hP0 hE0]
  have h3E1 : (0 : ℝ) < 3 * E + 1 := by linarith only [hE0]
  have hMμ0 : 0 < Mμ := by
    rw [hMμ]
    exact lt_min hζpos (lt_min (div_pos (mul_pos hζpos hθ'0) hPE1)
      (lt_min (div_pos hδg h3E1) (div_pos hrI h3E1)))
  obtain ⟨μq, hμq0, hμqZ⟩ := exists_rat_btwn hMμ0
  obtain ⟨μ, hμ⟩ : ∃ μ : ℝ, μ = (μq : ℝ) := ⟨_, rfl⟩
  have hμpos : 0 < μ := by rw [hμ]; exact_mod_cast hμq0
  have hμlt : μ < Mμ := by rw [hμ]; exact hμqZ
  have hμζ : μ ≤ ζ := by
    have : Mμ ≤ ζ := by rw [hMμ]; exact min_le_left _ _
    linarith only [this, hμlt]
  have hμP : μ * (P * E + 1) < ζ * θ' / 8 := by
    have hMA : Mμ ≤ ζ * θ' / (8 * (P * E + 1)) := by
      rw [hMμ]; exact (min_le_right _ _).trans (min_le_left _ _)
    have h1 := hμlt.trans_le hMA
    rw [lt_div_iff₀ hPE1] at h1
    linarith only [h1]
  have hμδ : 3 * μ * E < δg := by
    have hMB : Mμ ≤ δg / (3 * E + 1) := by
      rw [hMμ]; exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    have h1 := hμlt.trans_le hMB
    rw [lt_div_iff₀ h3E1] at h1
    linarith only [h1, hμpos]
  have hμI : 3 * μ * E < rI := by
    have hMC : Mμ ≤ rI / (3 * E + 1) := by
      rw [hMμ]; exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    have h1 := hμlt.trans_le hMC
    rw [lt_div_iff₀ h3E1] at h1
    linarith only [h1, hμpos]
  -- the rational shape and base of the moving interval
  obtain ⟨rQ, hrQ⟩ : ∃ rQ : Fin d → ℚ, rQ = fun j => ζq * rq j + (-3 * μq) * re j := ⟨_, rfl⟩
  have hQeq : ratPoint rQ = ζ • ratPoint rq + (-(3 * μ)) • ratPoint re := by
    rw [hrQ, ratPoint_comb, hζ, hμ]
    push_cast
    ring_nf
  have hQint : ratPoint rQ ∈ interior (linfCone active.1 active.2) := by
    apply hballI
    rw [mem_ball, dist_eq_norm, hQeq]
    have hsub : ζ • ratPoint rq + (-(3 * μ)) • ratPoint re - ζ • ratPoint rq =
        (-(3 * μ)) • ratPoint re := by abel
    rw [hsub, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (by linarith only [hμpos] : (0:ℝ) < 3 * μ),
      ← hE]
    exact hμI
  have hcx0 : 0 < c x0 := by rw [← hψx0]; exact hc0
  have hKs' : ∀ q ∈ linfCone active.1 active.2, ∀ t : ℝ, 0 ≤ t →
      t • q ∈ linfCone active.1 active.2 :=
    fun q hq t ht => linfCone_smul_mem active.1 active.2 hq ht
  have hKa' : ∀ q ∈ linfCone active.1 active.2, ∀ q' ∈ linfCone active.1 active.2,
      q + q' ∈ linfCone active.1 active.2 :=
    fun q hq q' hq' => linfCone_add_mem active.1 active.2 hq hq'
  -- the rational base of the moving interval
  have hμhalf : (0 : ℝ) < μ * ρe / 2 := half_pos (mul_pos hμpos hρe)
  obtain ⟨ra, hra⟩ := exists_ratPoint_near (x0 + (μ + μ) • ratPoint re) hμhalf
  have hb : ‖ratPoint ra - x0 - (μ + μ) • ratPoint re‖ < μ * ρe / 2 := by
    rw [show ratPoint ra - x0 - (μ + μ) • ratPoint re =
      ratPoint ra - (x0 + (μ + μ) • ratPoint re) by abel]
    exact hra
  have hQn : ‖ratPoint rQ‖ ≤ ζ * Nq + 3 * μ * E := by
    rw [hQeq]
    calc ‖ζ • ratPoint rq + (-(3 * μ)) • ratPoint re‖
        ≤ ‖ζ • ratPoint rq‖ + ‖(-(3 * μ)) • ratPoint re‖ := norm_add_le _ _
      _ = ζ * Nq + 3 * μ * E := by
          rw [hQnorm, norm_smul, Real.norm_eq_abs, abs_neg,
            abs_of_pos (by linarith only [hμpos] : (0:ℝ) < 3 * μ), ← hE]
  have ha : ‖ratPoint ra - x0‖ ≤ μ * ρe / 2 + 2 * μ * E := by
    have h1 : ratPoint ra - x0 = (ratPoint ra - x0 - (μ + μ) • ratPoint re) +
        (μ + μ) • ratPoint re := by abel
    have h2 : ‖(μ + μ) • ratPoint re‖ = 2 * μ * E := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith only [hμpos] : (0:ℝ) < μ + μ), ← hE]
      ring
    rw [h1]
    exact (norm_add_le _ _).trans (by linarith only [hb, h2])
  -- the moving interval lies in the neighbourhood `closedBall x0 r0`
  have hcont : ∀ z ∈ coneInterval (linfCone active.1 active.2) (ratPoint rQ),
      ratPoint ra + z ∈ U := by
    intro z hz
    have hzn := norm_le_of_mem_coneInterval hz
    rw [← hsd] at hzn
    have hsz : sd * ‖ratPoint rQ‖ ≤ sd * (ζ * Nq + 3 * μ * E) :=
      mul_le_mul_of_nonneg_left hQn hsd0
    have hsz2 : sd * (μ * E) ≤ sd * (ζ * E) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hμζ hE0) hsd0
    have hsz3 : sd * (ζ * Nq + 3 * μ * E) = sd * (ζ * Nq) + 3 * (sd * (μ * E)) := by ring
    have hm1 : μ * ρe / 2 ≤ ζ * ρe / 2 := by
      have := mul_le_mul_of_nonneg_right hμζ hρe.le
      linarith only [this]
    have hm2 : 2 * μ * E ≤ 2 * (ζ * E) := by
      have := mul_le_mul_of_nonneg_right hμζ hE0
      have e : 2 * μ * E = 2 * (μ * E) := by ring
      linarith only [this, e]
    have hΓe : ζ * Γ = ζ * ρe / 2 + 2 * (ζ * E) + sd * (ζ * Nq) + 3 * (sd * (ζ * E)) := by
      rw [hΓ]
      ring
    have hdist : ‖ratPoint ra + z - x0‖ ≤ ζ * Γ := by
      have h1 : ratPoint ra + z - x0 = (ratPoint ra - x0) + z := by abel
      rw [h1]
      refine (norm_add_le _ _).trans ?_
      linarith only [ha, hzn, hsz, hsz2, hsz3, hm1, hm2, hΓe]
    exact hK0U (mem_closedBall.2 (by rw [dist_eq_norm]; linarith only [hdist, hζΓ]))
  -- the shift `Q0 - Q - 2 μ e` lies in the cone
  have hQ' : ζ • ratPoint rq - ratPoint rQ - (2 * μ) • ratPoint re ∈
      linfCone active.1 active.2 := by
    have h1 : ζ • ratPoint rq - ratPoint rQ - (2 * μ) • ratPoint re = μ • ratPoint re := by
      rw [hQeq]
      module
    rw [h1]
    exact hKs' (ratPoint re) heK μ hμpos.le
  -- the moving-interval count, from the rational family
  obtain ⟨M, hM⟩ := exists_nat_one_div_lt (show (0 : ℝ) <
      min (ζ * θ' / 8) (min (ζ * Gq / 8) (ρ / 4)) from
    lt_min (div_pos (mul_pos hζpos hθ'0) (by norm_num))
      (lt_min (div_pos (mul_pos hζpos hGq0) (by norm_num)) (div_pos hρ (by norm_num))))
  have hεMI1 : 1 / ((M : ℝ) + 1) ≤ ζ * θ' / 8 := hM.le.trans (min_le_left _ _)
  have hεMI2 : 1 / ((M : ℝ) + 1) ≤ ζ * Gq / 8 :=
    hM.le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hεMI3 : 1 / ((M : ℝ) + 1) ≤ ρ / 4 :=
    hM.le.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hMBE := hMI rQ ra M hQint hcont
  -- the baseline tolerance
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = min (c x0 / 2) (min (ζ * θ' / 8) (ρ / 4)) := ⟨_, rfl⟩
  have hε0 : 0 < ε := by
    rw [hε]
    exact lt_min (by linarith only [hcx0]) (lt_min (div_pos (mul_pos hζpos hθ'0) (by norm_num))
      (div_pos hρ (by norm_num)))
  have hεC : ε ≤ c x0 / 2 := by rw [hε]; exact min_le_left _ _
  have hεζ : ε ≤ ζ * θ' / 8 := by rw [hε]; exact (min_le_right _ _).trans (min_le_left _ _)
  have hερ : ε ≤ ρ / 4 := by rw [hε]; exact (min_le_right _ _).trans (min_le_right _ _)
  -- the numerical size of the baseline and of the radius
  have hηΛ1 : η * Λ ≤ 1 := by linarith only [hηΛ, hθ'1]
  have hRHSeq : ζ * (‖gradient ψ x0‖ * (Nq + 1 + ‖ratPoint re‖) +
      η * (1 + ‖ratPoint re‖ + Real.sqrt (d : ℝ) * Nq)) + ε ≤ ζ * (P * (Nq + 1 + E)) + ζ + ε := by
    rw [← hP, ← hE, ← hsd]
    have e1 : η * (1 + E + sd * Nq) = η * Λ := by rw [hΛ]
    have e2 : ζ * (P * (Nq + 1 + E) + η * (1 + E + sd * Nq)) =
        ζ * (P * (Nq + 1 + E)) + ζ * (η * Λ) := by
      rw [e1]
      ring
    have e3 : ζ * (η * Λ) ≤ ζ * 1 := mul_le_mul_of_nonneg_left hηΛ1 hζpos.le
    linarith only [e2, e3]
  have hRHSb : ζ * (‖gradient ψ x0‖ * (Nq + 1 + ‖ratPoint re‖) +
      η * (1 + ‖ratPoint re‖ + Real.sqrt (d : ℝ) * Nq)) + ε < ψ x0 := by
    have := hRHSeq
    rw [hψx0]
    linarith only [this, hζY', hεC, hζpos]
  have hYexp : ζ * Ycap = ζ * (P * (Nq + 1 + E)) + 2 * (ζ * Gq) + 2 * ζ := by
    rw [hYcap]
    ring
  have hζGq0 : 0 < ζ * Gq := mul_pos hζpos hGq0
  have hL0 : ∀ y : Space d, ‖y - x0‖ < ζ →
      0 ≤ oneConeBase (gradient ψ x0) (ratPoint re) (ζ • ratPoint rq) x0 y (ψ x0) μ η ε := by
    intro y hy
    have hb' := oneConeBase_abs_le (gradient ψ x0) (ratPoint re) (ζ • ratPoint rq) x0 y
      (ψ x0) μ η ε ζ Nq hy hμpos.le hμζ hη0.le hε0.le hQnorm.le hζpos.le
    have := (abs_le.1 hb').1
    linarith only [this, hRHSb]
  have hRad : ∀ y : Space d, ‖y - x0‖ < ζ →
      oneConeRad (ratPoint re) (ζ • ratPoint rq) x0 y μ ≤ ζ * Λ := by
    intro y hy
    have h1 := oneConeRad_le (ratPoint re) (ζ • ratPoint rq) x0 y hy hμζ hQnorm.le
    have e : ζ * (1 + ‖ratPoint re‖ + Real.sqrt (d : ℝ) * Nq) = ζ * Λ := by
      rw [hΛ, ← hE, ← hsd]
    linarith only [h1, e]
  have hRr0 : ∀ y : Space d, ‖y - x0‖ < ζ →
      oneConeRad (ratPoint re) (ζ • ratPoint rq) x0 y μ ≤ r0 :=
    fun y hy => (hRad y hy).trans hζΛr0.le
  have hRrT : ∀ y : Space d, ‖y - x0‖ < ζ →
      oneConeRad (ratPoint re) (ζ • ratPoint rq) x0 y μ < rT :=
    fun y hy => (hRad y hy).trans_lt hζΛ
  have hRrN : ∀ y : Space d, ‖y - x0‖ < ζ →
      oneConeRad (ratPoint re) (ζ • ratPoint rq) x0 y μ < rN :=
    fun y hy => (hRad y hy).trans_lt hζΛN
  -- the shape at the moving interval is close to `ζ g(q)`
  have hdQ : dist (ratPoint rQ) (ζ • ratPoint rq) < δg := by
    rw [dist_eq_norm, hQeq]
    have hsub : ζ • ratPoint rq + (-(3 * μ)) • ratPoint re - ζ • ratPoint rq =
        (-(3 * μ)) • ratPoint re := by abel
    rw [hsub, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (by linarith only [hμpos] : (0:ℝ) < 3 * μ),
      ← hE]
    exact hμδ
  have hGb := hδgball hdQ
  rw [Real.dist_eq, hgζ] at hGb
  obtain ⟨hGlo, hGhi⟩ := abs_lt.1 hGb
  have hcap : ∀ y : Space d, ‖y - x0‖ < ζ →
      oneConeBase (gradient ψ x0) (ratPoint re) (ζ • ratPoint rq) x0 y (ψ x0) μ η ε +
        g active (ratPoint rQ) + 1 / ((M : ℝ) + 1) ≤ ψ x0 + ρ := by
    intro y hy
    have hb' := oneConeBase_abs_le (gradient ψ x0) (ratPoint re) (ζ • ratPoint rq) x0 y
      (ψ x0) μ η ε ζ Nq hy hμpos.le hμζ hη0.le hε0.le hQnorm.le hζpos.le
    have := (abs_le.1 hb').2
    have hYb : ζ * Ycap < ρ / 4 := hζY
    linarith only [this, hYb, hRHSeq, hYexp, hζGq0, hεc2, hερ, hεMI3, hGhi, hζpos, hρ]
  have hGε : 0 < g active (ratPoint rQ) - 1 / ((M : ℝ) + 1) := by
    linarith only [hGlo, hεc2, hεMI2, hζGq0]
  have hEv := oneCone_eventual_limit (by omega) active hp hKs' hKa' hρe hball hc0 hη0.le hρ
    hζpos hTaylor hN hμpos hb hQ' hfinX hstrictX (huE ε hε0) hwE hMBE hGε hRr0 hRrT hRrN
    hL0 hcap hkk hyy hu
  -- the algebraic conclusion
  rw [real_inner_smul_right, hQnorm, ← hE, ← hsd] at hEv
  have hpe : ‖gradient ψ x0‖ * ‖ratPoint re‖ ≥ -⟪gradient ψ x0, ratPoint re⟫_ℝ := by
    have := abs_real_inner_le_norm (gradient ψ x0) (ratPoint re)
    linarith only [this, neg_abs_le ⟪gradient ψ x0, ratPoint re⟫_ℝ]
  have hμpe : -(μ * (P * E)) ≤ μ * ⟪gradient ψ x0, ratPoint re⟫_ℝ := by
    have h1 := mul_le_mul_of_nonneg_left (neg_le_neg hpe) hμpos.le
    have h2 : μ * -(‖gradient ψ x0‖ * ‖ratPoint re‖) = -(μ * (P * E)) := by
      rw [← hP, ← hE]
      ring
    linarith only [h1, h2]
  have hμPE : μ * (P * E) ≤ ζ * θ' / 8 := by
    have e : μ * (P * E + 1) = μ * (P * E) + μ := by ring
    linarith only [hμP, e, hμpos]
  have hK1 : μ * E + sd * (ζ * Nq) ≤ ζ * (E + sd * Nq) := by
    have := mul_le_mul_of_nonneg_right hμζ hE0
    have e : ζ * (E + sd * Nq) = ζ * E + sd * (ζ * Nq) := by ring
    linarith only [this, e]
  have hEηΛ : η * (E + sd * Nq) ≤ θ' / 8 := by
    have h1 : η * (E + sd * Nq) ≤ η * Λ :=
      mul_le_mul_of_nonneg_left (by rw [hΛ]; linarith only []) hη0.le
    linarith only [h1, hηΛ]
  have hηE : η * (μ * E + sd * (ζ * Nq)) ≤ ζ * θ' / 8 := by
    have h1 := mul_le_mul_of_nonneg_left hK1 hη0.le
    have h2 : η * (ζ * (E + sd * Nq)) = ζ * (η * (E + sd * Nq)) := by ring
    have h3 := mul_le_mul_of_nonneg_left hEηΛ hζpos.le
    have h4 : ζ * (θ' / 8) = ζ * θ' / 8 := by ring
    linarith only [h1, h2, h3, h4]
  have hζθ : ζ * θ' ≤ ζ * θ := mul_le_mul_of_nonneg_left hθ'θ hζpos.le
  have key : ζ * Gq ≤ ζ * (-⟪gradient ψ x0, ratPoint rq⟫_ℝ + θ) := by
    have e5 : ζ * (-⟪gradient ψ x0, ratPoint rq⟫_ℝ + θ) =
        -(ζ * ⟪gradient ψ x0, ratPoint rq⟫_ℝ) + ζ * θ := by ring
    rw [e5]
    have hεc1' := hεc1
    linarith only [hEv, hμpe, hμPE, hηE, hεζ, hεMI1, hGlo, hεc1', hζθ, mul_pos hζpos hθ'0]
  rw [← hGq]
  exact le_of_mul_le_mul_left key hζpos

end ParetoPeeling.HigherDim
