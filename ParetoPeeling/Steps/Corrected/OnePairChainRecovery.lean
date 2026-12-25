import ParetoPeeling.Steps.Corrected.OnePairCapRecovery

/-! # Chain bounds along recovering sequences -/

open Filter Set Topology
open scoped ENNReal

namespace ParetoPeeling

/-- If every sufficiently high backward-cone point is localized to a fixed set,
the asymptotic chain bound on that set dominates the height cutoff. -/
theorem onePair_recovery_cutoff_le_chain {φ : PlanarNorm} {p : Plane} (hp : p ∈ φ.cornerSet)
    {A : ℕ → Set Plane} (hfin : ∀ n, (A n).Finite) {k : ℕ → ℕ} {y : ℕ → Plane}
    (hk : Tendsto k atTop atTop) {m η B : ℝ} (hηm : η ≤ m) (hB : 0 ≤ B)
    (hrec : Tendsto (fun j => rescaledHeight φ (k j) (A (k j)) (y j)) atTop (𝓝 m))
    {S : Set Plane}
    (hloc : ∀ᶠ j in atTop, ∀ z, y j - z ∈ φ.flatCone p →
      m - η ≤ rescaledHeight φ (k j) (A (k j)) z →
      qLinearMap (φ.flatW p) (φ.flatV p) z ∈ S)
    (hchain : limsup (fun n : ℕ =>
      (longestChain (S ∩ qLinearMap (φ.flatW p) (φ.flatV p) '' A n) : ℝ≥0∞) /
        (n : ℝ≥0∞) ^ (1 / 2 : ℝ)) atTop ≤ ENNReal.ofReal B) :
    η ≤ B := by
  by_contra hbad
  have hgap : 0 < η - B := by linarith
  let ε := (η - B) / 4
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hBp : 0 < B + ε := by linarith
  have hch := Filter.eventually_lt_of_limsup_lt (hchain.trans_lt
    ((ENNReal.ofReal_lt_ofReal_iff hBp).2 (by linarith : B < B + ε)))
  have hpow : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (-(1 / 2 : ℝ)) < ε := by
    have ht := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp tendsto_natCast_atTop_atTop
    exact ht.eventually (gt_mem_nhds hε)
  have hev : ∀ᶠ j in atTop, rescaledHeight φ (k j) (A (k j)) (y j) ≤ m - η + B + 2 * ε := by
    filter_upwards [hloc, hk.eventually hch, hk.eventually hpow,
      hk.eventually (eventually_ge_atTop 1)] with j hj h3 h4 h5
    let n := k j
    have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 h5
    have hrn : (n : ℝ) ^ (-(1 / 2 : ℝ)) * (n : ℝ) ^ (1 / 2 : ℝ) = 1 := by
      rw [← Real.rpow_add hn0]; norm_num
    have hr0 : 0 ≤ (n : ℝ) ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hn0.le _
    have hs0 : 0 ≤ (n : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_nonneg hn0.le _
    let L : ℕ := ⌈(n : ℝ) ^ (1 / 2 : ℝ) * (m - η)⌉₊
    have hL1 : (n : ℝ) ^ (1 / 2 : ℝ) * (m - η) ≤ L := Nat.le_ceil _
    have hL2 : (L : ℝ) < (n : ℝ) ^ (1 / 2 : ℝ) * (m - η) + 1 :=
      Nat.ceil_lt_add_one (mul_nonneg hs0 (by linarith))
    have hincl : qLinearMap (φ.flatW p) (φ.flatV p) ''
        (A n ∩ interior (peel φ (A n) L) ∩ {z | ConeLE (φ.flatCone p) z (y j)}) ⊆
          S ∩ qLinearMap (φ.flatW p) (φ.flatV p) '' A n := by
      rintro _ ⟨z, ⟨⟨hzA, hzint⟩, hzq⟩, rfl⟩
      refine ⟨hj z hzq ?_, z, hzA, rfl⟩
      have hne := height_ne_top (φ := φ) (hfin n) z
      have h6 := ENat.toNat_le_toNat (Prop43Conditional.coe_le_height_of_mem_interior_peel hzint) hne
      rw [ENat.toNat_coe] at h6
      have h7 : (L : ℝ) ≤ ((height φ (A n) z).toNat : ℝ) := by exact_mod_cast h6
      change m - η ≤ (n : ℝ) ^ (-(1 / 2 : ℝ)) * ((height φ (A n) z).toNat : ℝ)
      calc m - η = (n : ℝ) ^ (-(1 / 2 : ℝ)) * ((n : ℝ) ^ (1 / 2 : ℝ) * (m - η)) := by
            rw [← mul_assoc, hrn, one_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_left (hL1.trans h7) hr0
    have hH : height φ (A n) (y j) ≤ L + longestChain
        (S ∩ qLinearMap (φ.flatW p) (φ.flatV p) '' A n) := by
      refine (Prop43Conditional.height_le_add_longestChain (hfin n) hp L (y j)).trans ?_
      gcongr
      exact longestChain_mono hincl
    have hfinS : (S ∩ qLinearMap (φ.flatW p) (φ.flatV p) '' A n).Finite :=
      ((hfin n).image _).subset inter_subset_right
    have hCh := (Prop43Conditional.longestChain_le_encard _).trans_lt hfinS.encard_lt_top
    obtain ⟨c, hc⟩ := ENat.ne_top_iff_exists.1 hCh.ne
    have hkb := rpow_neg_half_mul_toNat_le (le_refl _) h5 ENNReal.ofReal_ne_top h3
    rw [← hc, ENat.toNat_coe, ENNReal.toReal_ofReal hBp.le] at hkb
    rw [← hc, show ((L : ℕ∞) + (c : ℕ∞)) = ((L + c : ℕ) : ℕ∞) by push_cast; rfl] at hH
    have hHn := ENat.toNat_le_toNat hH (ENat.coe_ne_top _)
    rw [ENat.toNat_coe] at hHn
    have hcast : ((height φ (A n) (y j)).toNat : ℝ) ≤ (L : ℝ) + (c : ℝ) := by exact_mod_cast hHn
    change (n : ℝ) ^ (-(1 / 2 : ℝ)) * ((height φ (A n) (y j)).toNat : ℝ) ≤ _
    have e1 := mul_le_mul_of_nonneg_left hL2.le hr0
    have e2 : (n : ℝ) ^ (-(1 / 2 : ℝ)) * ((n : ℝ) ^ (1 / 2 : ℝ) * (m - η) + 1) =
        (m - η) + (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
      rw [mul_add, ← mul_assoc, hrn, one_mul, mul_one]
    have e3 := mul_le_mul_of_nonneg_left hcast hr0
    rw [mul_add] at e3
    linarith
  have hlim := le_of_tendsto hrec hev
  dsimp [ε] at hlim
  linarith

end ParetoPeeling
