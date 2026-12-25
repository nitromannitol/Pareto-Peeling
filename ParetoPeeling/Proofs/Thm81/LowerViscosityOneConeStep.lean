import ParetoPeeling.Proofs.Thm81.LowerViscosityOneConeEnclose
import ParetoPeeling.Proofs.Thm81.LowerViscosityOneConeChain
import ParetoPeeling.Proofs.Thm81.LowerViscosityOneConeNorm
import ParetoPeeling.Steps.Thm81.ActiveConeLongestChain

/-! # The one-active-cone lower bound at one sample (A1): chains in a moving interval

For a sample `X` and a query `y` near the contact point `x0`, the sampled points of a moving cone
interval `a + [0, Q]_K` (with `a` a rational base) lie above `y` after the shift `μ e`, and form a
strict chain in the cone order. Their number `m` is the chain count of `Thm81MovingIntervalBounds`.
The points lie above the baseline `oneConeBase`, obtained from the first-order expansion of the test
at `x0` and the uniform lower test. The height bound of the active cone then gives the rescaled
height at `y` at least `oneConeBase - n^{-1/d} + g - ε`, where `g` is the shape at `Q`. -/

open Set Filter Topology Metric
open scoped InnerProductSpace

namespace ParetoPeeling.HigherDim

/-- The radius `‖y - x0‖ + μ ‖e‖ + √d ‖Q0‖` bounding the chain points about `x0`. -/
noncomputable def oneConeRad {d : ℕ} (e Q0 x0 y : Space d) (μ : ℝ) : ℝ :=
  ‖y - x0‖ + μ * ‖e‖ + Real.sqrt (d : ℝ) * ‖Q0‖

/-- The baseline level at the chain points, from the first-order expansion of the test at `x0`. -/
noncomputable def oneConeBase {d : ℕ} (p e Q0 x0 y : Space d) (ψx0 μ η ε : ℝ) : ℝ :=
  ψx0 + ⟪p, Q0⟫_ℝ + ⟪p, y - x0⟫_ℝ + μ * ⟪p, e⟫_ℝ - η * oneConeRad e Q0 x0 y μ - ε

variable {d : ℕ}

/-- One sample, one query: the rescaled height at `y` is at least the baseline minus the scale,
plus the count of the moving interval minus its error. -/
theorem oneCone_query_lower (active : Fin d × Bool) {p : Space d}
    (hp : ∀ w ∈ linfCone active.1 active.2, ⟪p, w⟫_ℝ ≤ 0)
    (hKs : ∀ q ∈ linfCone active.1 active.2, ∀ t : ℝ, 0 ≤ t → t • q ∈ linfCone active.1 active.2)
    (hKa : ∀ q ∈ linfCone active.1 active.2, ∀ q' ∈ linfCone active.1 active.2,
      q + q' ∈ linfCone active.1 active.2)
    {e : Space d} {ρe : ℝ} (hρe : 0 < ρe)
    (hball : Metric.ball e ρe ⊆ linfCone active.1 active.2)
    {ψ : Space d → ℝ} {x0 : Space d} (hc0 : 0 < ψ x0)
    {η ε εMI G ρ rT r0 rN : ℝ} (hη : 0 ≤ η) (hρ : 0 < ρ)
    (hTaylor : ∀ w : Space d, ‖w - x0‖ < rT → ψ x0 + ⟪p, w - x0⟫_ℝ - η * ‖w - x0‖ ≤ ψ w)
    {N : Set (Space d)} (hN : ∀ w : Space d, ‖w - x0‖ < rN → w ∈ N)
    {Q0 Q a y : Space d} {μ : ℝ} (hμ : 0 < μ)
    (hb : ‖a - x0 - (μ + μ) • e‖ < μ * ρe / 2) (hy : ‖x0 - y‖ < μ * ρe / 2)
    (hQ : Q0 - Q - (2 * μ) • e ∈ linfCone active.1 active.2)
    {n : ℕ} (hn : 1 ≤ n) {X : Set (Space d)} (hfin : X.Finite)
    (hstrict : ∀ x ∈ X, ∀ z ∈ X, x ≠ z → ConeLE (linfCone active.1 active.2) x z →
      z - x ∈ interior (linfCone active.1 active.2))
    (hlow : ∀ w : Space d, ‖w - x0‖ ≤ r0 → ψ w - ε < rescaledHeight linfNorm n X w)
    (hwit : ∀ ks : Fin d × Bool, ks ≠ active → ∃ w ∈ X,
      ψ x0 + ρ < rescaledHeight linfNorm n X w ∧ ∀ z ∈ N, w - z ∈ strictCone ks.1 ks.2)
    (hMB : |(n : ℝ) ^ (-(1 / (d : ℝ))) *
      ((coneLongestChain (linfCone active.1 active.2)
        (X ∩ {w | w - a ∈ coneInterval (linfCone active.1 active.2) Q})).toNat : ℝ) - G| ≤ εMI)
    (hGε : 0 < G - εMI)
    (hRr0 : oneConeRad e Q0 x0 y μ ≤ r0) (hRrT : oneConeRad e Q0 x0 y μ < rT)
    (hRrN : oneConeRad e Q0 x0 y μ < rN)
    (hL0 : 0 ≤ oneConeBase p e Q0 x0 y (ψ x0) μ η ε)
    (hcap : oneConeBase p e Q0 x0 y (ψ x0) μ η ε + G + εMI ≤ ψ x0 + ρ) :
    oneConeBase p e Q0 x0 y (ψ x0) μ η ε - (n : ℝ) ^ (-(1 / (d : ℝ))) + G - εMI ≤
      rescaledHeight linfNorm n X y := by
  classical
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  have hn_pos : 0 < n := by omega
  have hs0 : 0 < (n : ℝ) ^ (-(1 / (d : ℝ))) := Real.rpow_pos_of_pos hn' _
  have ht0 : 0 < (n : ℝ) ^ (1 / (d : ℝ)) := Real.rpow_pos_of_pos hn' _
  have hst : (n : ℝ) ^ (-(1 / (d : ℝ))) * (n : ℝ) ^ (1 / (d : ℝ)) = 1 := by
    rw [← Real.rpow_add hn', neg_add_cancel, Real.rpow_zero]
  set s : ℝ := (n : ℝ) ^ (-(1 / (d : ℝ))) with hs_def
  set t : ℝ := (n : ℝ) ^ (1 / (d : ℝ)) with ht_def
  set L0 : ℝ := oneConeBase p e Q0 x0 y (ψ x0) μ η ε with hL0_def
  set B : Set (Space d) := X ∩ {w | w - a ∈ coneInterval (linfCone active.1 active.2) Q}
    with hB_def
  have hBX : B ⊆ X := Set.inter_subset_left
  have hBfin : B.Finite := hfin.subset hBX
  -- the moving interval at `a` lies inside the moving interval at `y + μ e`
  have hencl := oneCone_enclose_subset (δ := μ) hKs hKa hball hμ hb hy hQ
  have hmemQ : ∀ w ∈ B, w - (y + μ • e) ∈ coneInterval (linfCone active.1 active.2) Q0 :=
    fun w hw => hencl hw.2
  have hdecomp : ∀ w : Space d, w - x0 = (y - x0) + μ • e + (w - (y + μ • e)) :=
    fun w => by abel
  have hRexp : oneConeRad e Q0 x0 y μ =
      ‖y - x0‖ + μ * ‖e‖ + Real.sqrt (d : ℝ) * ‖Q0‖ := rfl
  have hnormB : ∀ w ∈ B, ‖w - x0‖ ≤ oneConeRad e Q0 x0 y μ := by
    intro w hw
    have hv := norm_le_of_mem_coneInterval (hmemQ w hw)
    have h1 := norm_add_le ((y - x0) + μ • e) (w - (y + μ • e))
    have h2 := norm_add_le (y - x0) (μ • e)
    have h3 : ‖μ • e‖ = μ * ‖e‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hμ]
    rw [hdecomp w, hRexp]
    linarith
  have hpv : ∀ w ∈ B, ⟪p, Q0⟫_ℝ ≤ ⟪p, w - (y + μ • e)⟫_ℝ := by
    intro w hw
    have h := hp (Q0 - (w - (y + μ • e))) (hmemQ w hw).2
    rw [inner_sub_right] at h
    linarith
  have hinner : ∀ w ∈ B, ⟪p, w - x0⟫_ℝ =
      ⟪p, y - x0⟫_ℝ + μ * ⟪p, e⟫_ℝ + ⟪p, w - (y + μ • e)⟫_ℝ := by
    intro w _
    rw [hdecomp w, inner_add_right, inner_add_right, real_inner_smul_right]
  have hfirst : ∀ w ∈ B, w - y ∈ interior (linfCone active.1 active.2) := by
    intro w hw
    have h := oneCone_shift_mem_strictCone hKs hKa hρe hball hμ (hmemQ w hw)
    have e1 : w - y = μ • e + (w - (y + μ • e)) := by abel
    rw [e1]
    exact h
  have horder : ∀ x ∈ B, ∀ z ∈ B, x ≠ z → ConeLE (linfCone active.1 active.2) x z →
      z - x ∈ interior (linfCone active.1 active.2) :=
    fun x hx z hz hne hc => hstrict x (hBX hx) z (hBX hz) hne hc
  have hBN : ∀ w ∈ B, w ∈ N := fun w hw => hN w (lt_of_le_of_lt (hnormB w hw) hRrN)
  have hBK : ∀ w ∈ B, ‖w - x0‖ ≤ r0 := fun w hw => (hnormB w hw).trans hRr0
  have hBT : ∀ w ∈ B, ‖w - x0‖ < rT := fun w hw => lt_of_le_of_lt (hnormB w hw) hRrT
  have hyN : y ∈ N := by
    apply hN
    have h1 : ‖y - x0‖ ≤ oneConeRad e Q0 x0 y μ := by
      rw [hRexp]
      have := mul_nonneg hμ.le (norm_nonneg e)
      have := mul_nonneg (Real.sqrt_nonneg (d : ℝ)) (norm_nonneg Q0)
      linarith
    exact lt_of_le_of_lt h1 hRrN
  -- the integer level of the baseline
  set k : ℕ := ⌊t * L0⌋₊ with hk_def
  have hkL : s * (k : ℝ) ≤ L0 := by
    have h1 : (k : ℝ) ≤ t * L0 := Nat.floor_le (mul_nonneg ht0.le hL0)
    have h2 : s * (k : ℝ) ≤ s * (t * L0) := mul_le_mul_of_nonneg_left h1 hs0.le
    calc s * (k : ℝ) ≤ s * (t * L0) := h2
      _ = (s * t) * L0 := by ring
      _ = L0 := by rw [hst, one_mul]
  have hbase : ∀ w ∈ B, s * (k : ℝ) ≤ rescaledHeight linfNorm n X w := by
    intro w hw
    have h1 := hlow w (hBK w hw)
    have h2 := hTaylor w (hBT w hw)
    have h3 := hinner w hw
    have h4 := hpv w hw
    have h5 : η * ‖w - x0‖ ≤ η * oneConeRad e Q0 x0 y μ :=
      mul_le_mul_of_nonneg_left (hnormB w hw) hη
    have hLw : L0 < rescaledHeight linfNorm n X w := by
      rw [hL0_def]
      unfold oneConeBase
      linarith
    exact le_trans hkL hLw.le
  -- the integer level of the cap
  set cap : ℕ := ⌊t * (ψ x0 + ρ)⌋₊ with hcap_def
  have hwitness : ∀ ks : Fin d × Bool, ks ≠ active → ∃ w ∈ X,
      s * (cap : ℝ) ≤ rescaledHeight linfNorm n X w ∧ ∀ z ∈ N, w - z ∈ strictCone ks.1 ks.2 := by
    intro ks hks
    obtain ⟨w, hwX, hlev, hcone⟩ := hwit ks hks
    refine ⟨w, hwX, ?_, hcone⟩
    have h1 : (cap : ℝ) ≤ t * (ψ x0 + ρ) := Nat.floor_le (mul_nonneg ht0.le (by linarith))
    have h2 : s * (cap : ℝ) ≤ s * (t * (ψ x0 + ρ)) := mul_le_mul_of_nonneg_left h1 hs0.le
    have h3 : s * (t * (ψ x0 + ρ)) = ψ x0 + ρ := by rw [← mul_assoc, hst, one_mul]
    linarith
  -- the chain count of the moving interval
  have hsm_lo : G - εMI ≤ s * ((coneLongestChain (linfCone active.1 active.2) B).toNat : ℝ) := by
    have := (abs_le.1 hMB).1
    linarith
  have hsm_hi : s * ((coneLongestChain (linfCone active.1 active.2) B).toNat : ℝ) ≤ G + εMI := by
    have := (abs_le.1 hMB).2
    linarith
  set m : ℕ := (coneLongestChain (linfCone active.1 active.2) B).toNat with hm_def
  have hm_pos : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · exfalso
      rw [h0, Nat.cast_zero, mul_zero] at hsm_lo
      linarith
    · exact h0
  have hchain : (m : ℕ∞) ≤ coneLongestChain (linfCone active.1 active.2) B :=
    ENat.coe_toNat_le_self _
  have hlem := rescaledHeight_ge_of_active_cone_longestChain active hn_pos hfin hyN hm_pos hBX
    hBN hfirst horder hchain k cap hbase hwitness
  -- the cap is not reached
  have hkR : (k : ℝ) ≤ t * L0 := Nat.floor_le (mul_nonneg ht0.le hL0)
  have hmR : (m : ℝ) ≤ t * (G + εMI) := by
    have h1 : t * (s * (m : ℝ)) = (m : ℝ) := by rw [← mul_assoc, mul_comm t s, hst, one_mul]
    calc (m : ℝ) = t * (s * m) := h1.symm
      _ ≤ t * (G + εMI) := mul_le_mul_of_nonneg_left hsm_hi ht0.le
  have hkm : k + m ≤ cap := by
    apply Nat.le_floor
    push_cast
    calc (k : ℝ) + m ≤ t * L0 + t * (G + εMI) := add_le_add hkR hmR
      _ = t * (L0 + G + εMI) := by ring
      _ ≤ t * (ψ x0 + ρ) := mul_le_mul_of_nonneg_left hcap ht0.le
  have hmin : min (s * ((k : ℝ) + m)) (s * (cap : ℝ)) = s * ((k : ℝ) + m) := by
    apply min_eq_left
    apply mul_le_mul_of_nonneg_left _ hs0.le
    exact_mod_cast hkm
  rw [hmin] at hlem
  -- the lower bound on the integer level
  have hkl : L0 - s < s * (k : ℝ) := by
    have h1 : t * L0 < (k : ℝ) + 1 := Nat.lt_floor_add_one (t * L0)
    have h2 : s * (t * L0) < s * ((k : ℝ) + 1) := mul_lt_mul_of_pos_left h1 hs0
    have h3 : s * (t * L0) = L0 := by rw [← mul_assoc, hst, one_mul]
    have h4 : s * ((k : ℝ) + 1) = s * k + s := by ring
    linarith
  have hsum : s * ((k : ℝ) + m) = s * k + s * m := by ring
  linarith

end ParetoPeeling.HigherDim
