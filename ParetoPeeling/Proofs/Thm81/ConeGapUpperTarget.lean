import ParetoPeeling.Proofs.Thm81.ConeGapMovingUniform
import ParetoPeeling.Proofs.Thm81.ConeGapUpperUncontained
import ParetoPeeling.Proofs.Thm81.ConeGapFinite
import ParetoPeeling.Proofs.Thm81.ConeGapCover
import ParetoPeeling.Steps.Thm81.ChainShapeEnclosure
import ParetoPeeling.Steps.Thm81.ConeGeneratorBasis
import ParetoPeeling.Steps.Thm81.DirectionalMonotonicity
import ParetoPeeling.Steps.Thm81.Chains

/-! # Theorem 8.1: the universal upper moving-interval bound from the uncontained-base bound

`Thm81MovingIntervalUpperAE` (ConeGapMovingUniform.lean) follows from the uncontained-base upper chain
bound (G) (`Thm81UncontainedBaseUpperChain`, ConeGapUpperUncontained.lean), with no uniformity in the
base needed. Proof: for a target datum `(x, q, ε)`, a cone interval `y + [0,q]_K` with `y` near `x` is
contained in a translate `a' + [0,q']_K` of a slightly shifted and enlarged interval (deterministic
enclosure, `coneInterval_enclose`). The chain count of `X n` in the enclosing interval is bounded
almost surely eventually in `n` by (G) at a rational datum, with one almost-sure event per countable
datum. The chain count is monotone in the set, and `X n` is finite almost surely (`ConeGapFinite`). -/

open MeasureTheory ProbabilityTheory Filter Set

universe v

namespace ParetoPeeling.HigherDim

/-- Enclosure of a translated cone interval by a slightly shifted and enlarged one: if `e` is an
interior point of the cone with a Euclidean ball `B(e, r0)` in the cone, then for `y` near `x`, the
translate `y + [0,q]_K` lies in `a' + [0,q']_K` whenever `a'` is near `x - δ e` and `q'` is near
`q + 2δ e`, with the margins `δ r0 / 4`. -/
theorem coneInterval_enclose {d : ℕ} (k : Fin d) (s : Bool) {e : Space d} {r0 : ℝ}
    (hr0 : 0 < r0) (hball : Metric.ball e r0 ⊆ linfCone k s) {δ : ℝ} (hδ : 0 < δ)
    {x y q a' q' w : Space d} (hy : dist y x < δ * r0 / 4)
    (ha : dist a' (x - δ • e) < δ * r0 / 4) (hq' : dist q' (q + (2 * δ) • e) < δ * r0 / 4)
    (hw : w - y ∈ coneInterval (linfCone k s) q) :
    w - a' ∈ coneInterval (linfCone k s) q' := by
  -- points within `δ r0` of the scaled axis `δ e` lie in the cone
  have hscale : ∀ z : Space d, dist z (δ • e) < δ * r0 → z ∈ linfCone k s := by
    intro z hz
    have hu : δ⁻¹ • z ∈ Metric.ball e r0 := by
      rw [Metric.mem_ball, dist_eq_norm]
      have hid : δ⁻¹ • z - e = δ⁻¹ • (z - δ • e) := by
        rw [smul_sub, smul_smul, inv_mul_cancel₀ hδ.ne', one_smul]
      rw [hid, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hδ)]
      rw [dist_eq_norm] at hz
      calc δ⁻¹ * ‖z - δ • e‖ < δ⁻¹ * (δ * r0) := mul_lt_mul_of_pos_left hz (inv_pos.2 hδ)
        _ = r0 := by field_simp
    have hz' : z = δ • (δ⁻¹ • z) := by
      rw [smul_smul, mul_inv_cancel₀ hδ.ne', one_smul]
    rw [hz']
    exact linfCone_smul_mem k s (hball hu) hδ.le
  have hpos : 0 < δ * r0 := mul_pos hδ hr0
  have hA : w - a' ∈ linfCone k s := by
    have hid : w - a' = (w - y) + (δ • e + ((y - x) - (a' - (x - δ • e)))) := by abel
    rw [hid]
    refine linfCone_add_mem k s hw.1 (hscale _ ?_)
    have hv : ‖(y - x) - (a' - (x - δ • e))‖ < δ * r0 := by
      calc ‖(y - x) - (a' - (x - δ • e))‖ ≤ ‖y - x‖ + ‖a' - (x - δ • e)‖ := norm_sub_le _ _
        _ = dist y x + dist a' (x - δ • e) := by rw [dist_eq_norm, dist_eq_norm]
        _ < δ * r0 / 4 + δ * r0 / 4 := add_lt_add hy ha
        _ < δ * r0 := by linarith
    rw [dist_eq_norm, add_sub_cancel_left]
    exact hv
  have hB : q' - (w - a') ∈ linfCone k s := by
    have hid : q' - (w - a') = (q - (w - y)) +
        (δ • e + ((q' - (q + (2 * δ) • e)) + (a' - (x - δ • e)) + (x - y))) := by
      module
    rw [hid]
    refine linfCone_add_mem k s hw.2 (hscale _ ?_)
    have hv : ‖(q' - (q + (2 * δ) • e)) + (a' - (x - δ • e)) + (x - y)‖ < δ * r0 := by
      calc ‖(q' - (q + (2 * δ) • e)) + (a' - (x - δ • e)) + (x - y)‖
          ≤ ‖q' - (q + (2 * δ) • e)‖ + ‖a' - (x - δ • e)‖ + ‖x - y‖ :=
            norm_add₃_le
        _ = dist q' (q + (2 * δ) • e) + dist a' (x - δ • e) + dist y x := by
            rw [dist_eq_norm, dist_eq_norm, dist_eq_norm, norm_sub_rev x y]
        _ < δ * r0 / 4 + δ * r0 / 4 + δ * r0 / 4 := by linarith
        _ < δ * r0 := by linarith
    rw [dist_eq_norm, add_sub_cancel_left]
    exact hv
  exact ⟨hA, hB⟩

/-- **Reduction.** The universal upper moving-interval bound follows from the uncontained-base upper
chain bound (G). -/
theorem thm81MovingIntervalUpperAE_of_uncontained (hG : Thm81UncontainedBaseUpperChain.{v}) :
    Thm81MovingIntervalUpperAE.{v} := by
  intro d hd g hg U hU hUb Ω _ P _ X hX
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense (Space d × Space d)
  haveI : Countable D := hDc.to_subtype
  have hidx : ∀ i : ℕ × (Fin d × Bool) × D, ∀ᵐ ω ∂P,
      i.2.2.1.2 ∈ interior (linfCone i.2.1.1 i.2.1.2) → ∀ᶠ n : ℕ in atTop,
        (n : ℝ) ^ (-(1 / (d : ℝ))) *
          ((coneLongestChain (linfCone i.2.1.1 i.2.1.2)
            (X n ω ∩ {w | w - i.2.2.1.1 ∈ coneInterval (linfCone i.2.1.1 i.2.1.2) i.2.2.1.2})).toNat : ℝ) ≤
          g i.2.1 i.2.2.1.2 + 1 / ((i.1 : ℝ) + 1) := by
    intro i
    by_cases hq : i.2.2.1.2 ∈ interior (linfCone i.2.1.1 i.2.1.2)
    · filter_upwards [hG d hd g hg U hU hUb Ω P X hX i.2.1 i.2.2.1.2 hq i.2.2.1.1
        (1 / ((i.1 : ℝ) + 1)) (by positivity)] with ω hω
      exact fun _ => hω
    · exact Filter.Eventually.of_forall fun ω h => absurd h hq
  have hall := ae_all_iff.2 hidx
  filter_upwards [hall, coneGap_ae_finite_inside hU hUb X hX] with ω hω hfin
  intro ks q hq x ε hε
  -- an interior point of the cone and a ball around it inside the cone
  obtain ⟨e, he⟩ := linfCone_interior_nonempty ks.1 ks.2
  obtain ⟨r0, hr0, hball0⟩ := Metric.isOpen_iff.1 isOpen_interior e he
  have hballK : Metric.ball e r0 ⊆ linfCone ks.1 ks.2 := hball0.trans interior_subset
  -- a ball around q inside the interior
  obtain ⟨ρq, hρq, hballq⟩ := Metric.isOpen_iff.1 isOpen_interior q hq
  -- continuity of the shape at q
  obtain ⟨ρg, hρg, hgc⟩ := Metric.continuousWithinAt_iff.1
    ((hg ks).2.1 q (interior_subset hq)) (ε / 4) (by positivity)
  have hmin : 0 < min ρq ρg := lt_min hρq hρg
  have hmq : min ρq ρg ≤ ρq := min_le_left _ _
  have hmg : min ρq ρg ≤ ρg := min_le_right _ _
  -- the shift δ of the base and of the interval endpoint
  obtain ⟨δ, hδ, hδ1⟩ : ∃ δ : ℝ, 0 < δ ∧ 2 * δ * (‖e‖ + 1) ≤ min ρq ρg / 4 :=
    ⟨min ρq ρg / (8 * (‖e‖ + 1)), div_pos hmin (by positivity), le_of_eq (by field_simp; ring)⟩
  have hdist2 : dist (q + (2 * δ) • e) q ≤ min ρq ρg / 4 := by
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos (by positivity : (0 : ℝ) < 2 * δ)]
    nlinarith [norm_nonneg e]
  -- the approximation scale
  obtain ⟨κ, hκ, hκ1, hκ2⟩ : ∃ κ : ℝ, 0 < κ ∧ κ ≤ δ * r0 / 4 ∧ κ ≤ min ρq ρg / 4 :=
    ⟨min (δ * r0 / 4) (min ρq ρg / 4), lt_min (div_pos (mul_pos hδ hr0) (by norm_num))
        (div_pos hmin (by norm_num)), min_le_left _ _, min_le_right _ _⟩
  -- a point of the countable dense set near the target datum
  have hp0 : (x - δ • e, q + (2 * δ) • e) ∈ closure D := by
    rw [hDd.closure_eq]
    exact Set.mem_univ _
  obtain ⟨p, hpD, hpd⟩ := Metric.mem_closure_iff.1 hp0 κ hκ
  rw [Prod.dist_eq, max_lt_iff] at hpd
  obtain ⟨hpa, hpq⟩ := hpd
  -- the datum of the target at the approximation scale
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt (show (0 : ℝ) < ε / 4 by positivity)
  have hΦ := hω (m, ks, ⟨p, hpD⟩)
  -- the approximated shift stays in the interior and close to q
  have hqr_dist : dist p.2 q < min ρq ρg / 2 := by
    have h1 : dist p.2 (q + (2 * δ) • e) < κ := by
      rw [dist_comm]
      exact hpq
    have h2 : dist p.2 q ≤ dist p.2 (q + (2 * δ) • e) + dist (q + (2 * δ) • e) q :=
      dist_triangle _ _ _
    linarith
  have hqr_int : p.2 ∈ interior (linfCone ks.1 ks.2) :=
    hballq (Metric.mem_ball.2 (by linarith))
  have hgp : dist (g ks p.2) (g ks q) < ε / 4 :=
    hgc (interior_subset hqr_int) (Metric.mem_ball.2 (by linarith))
  -- the enclosing datum: the shifted base and enlarged interval
  have ha' : dist p.1 (x - δ • e) < δ * r0 / 4 := by
    rw [dist_comm]
    linarith
  have hq'' : dist p.2 (q + (2 * δ) • e) < δ * r0 / 4 := by
    rw [dist_comm]
    linarith
  refine ⟨δ * r0 / 4, div_pos (mul_pos hδ hr0) (by norm_num), ?_⟩
  filter_upwards [hΦ hqr_int, Filter.eventually_ge_atTop 1] with n hnΦ hn1
  intro y hy
  obtain ⟨hfinX, -⟩ := hfin n hn1
  have hsub : X n ω ∩ {w | w - y ∈ coneInterval (linfCone ks.1 ks.2) q} ⊆
      X n ω ∩ {w | w - p.1 ∈ coneInterval (linfCone ks.1 ks.2) p.2} :=
    Set.inter_subset_inter_right _ fun w hw =>
      coneInterval_enclose ks.1 ks.2 hr0 hballK hδ hy ha' hq'' hw
  have hle := coneLongestChain_mono_set (linfCone ks.1 ks.2) hsub
  have hfinS : (X n ω ∩ {w | w - p.1 ∈ coneInterval (linfCone ks.1 ks.2) p.2}).Finite :=
    hfinX.subset Set.inter_subset_left
  have hne : coneLongestChain (linfCone ks.1 ks.2)
      (X n ω ∩ {w | w - p.1 ∈ coneInterval (linfCone ks.1 ks.2) p.2}) ≠ ⊤ :=
    ne_top_of_le_ne_top hfinS.encard_lt_top.ne
      (coneLongestChain_le_encard_of_subset _ _)
  have hm2 := ENat.toNat_le_toNat hle hne
  have hc : (0 : ℝ) ≤ (n : ℝ) ^ (-(1 / (d : ℝ))) := Real.rpow_nonneg (Nat.cast_nonneg n) _
  have h3 : (n : ℝ) ^ (-(1 / (d : ℝ))) *
      ((coneLongestChain (linfCone ks.1 ks.2)
        (X n ω ∩ {w | w - y ∈ coneInterval (linfCone ks.1 ks.2) q})).toNat : ℝ) ≤
      (n : ℝ) ^ (-(1 / (d : ℝ))) *
      ((coneLongestChain (linfCone ks.1 ks.2)
        (X n ω ∩ {w | w - p.1 ∈ coneInterval (linfCone ks.1 ks.2) p.2})).toNat : ℝ) :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast hm2) hc
  have hgq : g ks p.2 < g ks q + ε / 4 := by
    have := abs_lt.1 (show |g ks p.2 - g ks q| < ε / 4 by
      rw [← Real.dist_eq]; exact hgp)
    linarith [this.2]
  have hmε : 1 / ((m : ℝ) + 1) < ε / 4 := hm
  show (n : ℝ) ^ (-(1 / (d : ℝ))) *
      ((coneLongestChain (linfCone ks.1 ks.2)
        (X n ω ∩ {w | w - y ∈ coneInterval (linfCone ks.1 ks.2) q})).toNat : ℝ) ≤ g ks q + ε
  linarith [h3, hnΦ, hgq, hmε]

/-- The universal upper moving-interval bound, from the Talagrand input (through (G)). -/
theorem thm81MovingIntervalUpperAE_of_talagrand (hTal : TalagrandProductConcentrationInput) :
    Thm81MovingIntervalUpperAE.{v} :=
  thm81MovingIntervalUpperAE_of_uncontained (coneGapUpper_uncontained_of_talagrand hTal)

end ParetoPeeling.HigherDim
