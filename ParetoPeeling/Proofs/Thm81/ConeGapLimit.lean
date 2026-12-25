import ParetoPeeling.Proofs.Thm81.ConeGapHalfRelaxed
import ParetoPeeling.Steps.Thm81.FinitePeeling

/-! # Theorem 8.1, cone-gap sub-step (c0): scaling and height facts for the cone-gap argument

* `coneGap_floor_scaled_tendsto`: `n^{-1/d} ⌊n^{1/d} c⌋` tends to `c` (the integer part at the
  scale `n^{1/d}` of a height level `c`).
* `coneGap_height_ne_top`, `coneGap_heightReal_ge`, `coneGap_toNat_le_add`: finiteness and
  real-valued comparisons of the peeling height of a finite cloud.
* `coneGap_limit_lower`: a lower bound on the heights of moving sample points, with the points
  converging to `z₀`, gives the same lower bound for the upper half-relaxed limit at `z₀`. -/

open Filter Set Topology

namespace ParetoPeeling.HigherDim

/-- The integer part of `n^{1/d} c`, rescaled by `n^{-1/d}`, tends to `c` for `c ≥ 0`. -/
theorem coneGap_floor_scaled_tendsto {d : ℕ} (hd : 0 < d) {c : ℝ} (hc : 0 ≤ c) :
    Tendsto (fun n : ℕ => (n : ℝ) ^ (-(1 / (d : ℝ))) *
      ((⌊(n : ℝ) ^ (1 / (d : ℝ)) * c⌋₊ : ℕ) : ℝ)) atTop (𝓝 c) := by
  have hexp : 0 < 1 / (d : ℝ) := by
    have : (0 : ℝ) < d := by exact_mod_cast hd
    positivity
  have hlow : Tendsto (fun n : ℕ => (n : ℝ) ^ (-(1 / (d : ℝ)))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop hexp).comp tendsto_natCast_atTop_atTop
  have hbounds : ∀ n : ℕ, 1 ≤ n →
      c - (n : ℝ) ^ (-(1 / (d : ℝ))) ≤ (n : ℝ) ^ (-(1 / (d : ℝ))) *
        ((⌊(n : ℝ) ^ (1 / (d : ℝ)) * c⌋₊ : ℕ) : ℝ) ∧
      (n : ℝ) ^ (-(1 / (d : ℝ))) * ((⌊(n : ℝ) ^ (1 / (d : ℝ)) * c⌋₊ : ℕ) : ℝ) ≤ c := by
    intro n hn
    have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
    have ha : 0 < (n : ℝ) ^ (1 / (d : ℝ)) := Real.rpow_pos_of_pos hnpos _
    have hb : (n : ℝ) ^ (-(1 / (d : ℝ))) = ((n : ℝ) ^ (1 / (d : ℝ)))⁻¹ :=
      Real.rpow_neg (Nat.cast_nonneg n) _
    have hab : (n : ℝ) ^ (-(1 / (d : ℝ))) * (n : ℝ) ^ (1 / (d : ℝ)) = 1 := by
      rw [hb, inv_mul_cancel₀ ha.ne']
    have hx : 0 ≤ (n : ℝ) ^ (1 / (d : ℝ)) * c := mul_nonneg ha.le hc
    have hfl1 : ((⌊(n : ℝ) ^ (1 / (d : ℝ)) * c⌋₊ : ℕ) : ℝ) ≤ (n : ℝ) ^ (1 / (d : ℝ)) * c :=
      Nat.floor_le hx
    have hfl2 : (n : ℝ) ^ (1 / (d : ℝ)) * c - 1 < ((⌊(n : ℝ) ^ (1 / (d : ℝ)) * c⌋₊ : ℕ) : ℝ) :=
      Nat.sub_one_lt_floor _
    have hbnn : 0 ≤ (n : ℝ) ^ (-(1 / (d : ℝ))) := Real.rpow_nonneg (Nat.cast_nonneg n) _
    constructor
    · have h1 : (n : ℝ) ^ (-(1 / (d : ℝ))) * ((n : ℝ) ^ (1 / (d : ℝ)) * c - 1) ≤
          (n : ℝ) ^ (-(1 / (d : ℝ))) * ((⌊(n : ℝ) ^ (1 / (d : ℝ)) * c⌋₊ : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_left hfl2.le hbnn
      have h2 : (n : ℝ) ^ (-(1 / (d : ℝ))) * ((n : ℝ) ^ (1 / (d : ℝ)) * c - 1) =
          c - (n : ℝ) ^ (-(1 / (d : ℝ))) := by
        linear_combination c * hab
      linarith
    · have h1 : (n : ℝ) ^ (-(1 / (d : ℝ))) * ((⌊(n : ℝ) ^ (1 / (d : ℝ)) * c⌋₊ : ℕ) : ℝ) ≤
          (n : ℝ) ^ (-(1 / (d : ℝ))) * ((n : ℝ) ^ (1 / (d : ℝ)) * c) :=
        mul_le_mul_of_nonneg_left hfl1 hbnn
      have h2 : (n : ℝ) ^ (-(1 / (d : ℝ))) * ((n : ℝ) ^ (1 / (d : ℝ)) * c) = c := by
        linear_combination c * hab
      linarith
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (g := fun n : ℕ => c - (n : ℝ) ^ (-(1 / (d : ℝ)))) ?_ tendsto_const_nhds ?_ ?_
  · have h := (tendsto_const_nhds (x := c)).sub hlow
    simpa using h
  · filter_upwards [eventually_ge_atTop 1] with n hn
    exact (hbounds n hn).1
  · filter_upwards [eventually_ge_atTop 1] with n hn
    exact (hbounds n hn).2

/-- The peeling height of a finite cloud is finite. -/
theorem coneGap_height_ne_top {d : ℕ} (hd : 0 < d) {A : Set (Space d)} (hA : A.Finite)
    (z : Space d) : height linfNorm A z ≠ ⊤ :=
  height_linf_ne_top ⟨0, hd⟩ hA z

/-- A height above the level `k` gives the real comparison `k ≤ heightReal`. -/
theorem coneGap_heightReal_ge {d : ℕ} {A : Set (Space d)} {z : Space d} {k : ℕ}
    (hh : height linfNorm A z ≠ ⊤) (hk : (k : ℕ∞) ≤ height linfNorm A z) :
    (k : ℝ) ≤ heightReal linfNorm A z := by
  unfold heightReal
  have h : (k : ℕ∞) ≤ ((height linfNorm A z).toNat : ℕ∞) := by
    rw [ENat.coe_toNat hh]
    exact hk
  exact_mod_cast h

/-- The height bound in real form: finite `H ≤ k + L` gives `H.toNat ≤ k + L.toNat`. -/
theorem coneGap_toNat_le_add {H L : ℕ∞} {k : ℕ} (hH : H ≠ ⊤) (hL : L ≠ ⊤)
    (h : H ≤ (k : ℕ∞) + L) : (H.toNat : ℝ) ≤ (k : ℝ) + (L.toNat : ℝ) := by
  have h2 : (H.toNat : ℕ∞) ≤ ((k + L.toNat : ℕ) : ℕ∞) := by
    rw [ENat.coe_toNat hH]
    calc H ≤ (k : ℕ∞) + L := h
      _ = ((k + L.toNat : ℕ) : ℕ∞) := by rw [Nat.cast_add, ENat.coe_toNat hL]
  have h3 : H.toNat ≤ k + L.toNat := by exact_mod_cast h2
  exact_mod_cast h3

/-- A lower bound on the heights of moving sample points passes to the upper half-relaxed limit at
the limit point. -/
theorem coneGap_limit_lower {d : ℕ} (hd : 0 < d) {X : ℕ → Set (Space d)}
    {N : ℕ → ℕ} {zj : ℕ → Space d} {z₀ : Space d} {c : ℝ} (hc : 0 ≤ c)
    (hN : Tendsto N atTop atTop) (hz : Tendsto zj atTop (𝓝 z₀))
    (hH : ∀ j, height linfNorm (X (N j)) (zj j) ≠ ⊤)
    (hS : ∀ j, ((⌊(N j : ℝ) ^ (1 / (d : ℝ)) * c⌋₊ : ℕ) : ℕ∞) ≤
      height linfNorm (X (N j)) (zj j)) :
    (c : EReal) ≤ upperHalfRelaxedLimit (fun n => rescaledHeight linfNorm n (X n)) z₀ := by
  have hfl : Tendsto (fun j => (N j : ℝ) ^ (-(1 / (d : ℝ))) *
      ((⌊(N j : ℝ) ^ (1 / (d : ℝ)) * c⌋₊ : ℕ) : ℝ)) atTop (𝓝 c) :=
    (coneGap_floor_scaled_tendsto hd hc).comp hN
  refine coneGap_coe_le_upperHalfRelaxed_of_tendsto (u := fun n => rescaledHeight linfNorm n (X n))
    hN hz hfl ?_
  refine Eventually.of_forall fun j => ?_
  have hreal := coneGap_heightReal_ge (hH j) (hS j)
  have hnn : 0 ≤ (N j : ℝ) ^ (-(1 / (d : ℝ))) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  show (N j : ℝ) ^ (-(1 / (d : ℝ))) * ((⌊(N j : ℝ) ^ (1 / (d : ℝ)) * c⌋₊ : ℕ) : ℝ) ≤
    (N j : ℝ) ^ (-(1 / (d : ℝ))) * heightReal linfNorm (X (N j)) (zj j)
  exact mul_le_mul_of_nonneg_left hreal hnn

/-- The scaled integer part is at most the level: `n^{-1/d} ⌊n^{1/d} c⌋ ≤ c` for `n ≥ 1`, `c ≥ 0`. -/
theorem coneGap_scaled_floor_le {d : ℕ} {n : ℕ} (hn : 1 ≤ n) {c : ℝ} (hc : 0 ≤ c) :
    (n : ℝ) ^ (-(1 / (d : ℝ))) * ((⌊(n : ℝ) ^ (1 / (d : ℝ)) * c⌋₊ : ℕ) : ℝ) ≤ c := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have ha : 0 < (n : ℝ) ^ (1 / (d : ℝ)) := Real.rpow_pos_of_pos hnpos _
  have hb : (n : ℝ) ^ (-(1 / (d : ℝ))) = ((n : ℝ) ^ (1 / (d : ℝ)))⁻¹ :=
    Real.rpow_neg (Nat.cast_nonneg n) _
  have hab : (n : ℝ) ^ (-(1 / (d : ℝ))) * (n : ℝ) ^ (1 / (d : ℝ)) = 1 := by
    rw [hb, inv_mul_cancel₀ ha.ne']
  have hx : 0 ≤ (n : ℝ) ^ (1 / (d : ℝ)) * c := mul_nonneg ha.le hc
  have hfl1 : ((⌊(n : ℝ) ^ (1 / (d : ℝ)) * c⌋₊ : ℕ) : ℝ) ≤ (n : ℝ) ^ (1 / (d : ℝ)) * c :=
    Nat.floor_le hx
  have hbnn : 0 ≤ (n : ℝ) ^ (-(1 / (d : ℝ))) := Real.rpow_nonneg (Nat.cast_nonneg n) _
  have h1 := mul_le_mul_of_nonneg_left hfl1 hbnn
  have h2 : (n : ℝ) ^ (-(1 / (d : ℝ))) * ((n : ℝ) ^ (1 / (d : ℝ)) * c) = c := by
    linear_combination c * hab
  linarith

/-- Monotonicity of the real value of finite extended naturals. -/
theorem coneGap_toNat_mono {A B : ℕ∞} (hA : A ≠ ⊤) (hB : B ≠ ⊤) (h : A ≤ B) :
    (A.toNat : ℝ) ≤ (B.toNat : ℝ) := by
  have h2 : (A.toNat : ℕ∞) ≤ (B.toNat : ℕ∞) := by
    rw [ENat.coe_toNat hA, ENat.coe_toNat hB]
    exact h
  have h3 : A.toNat ≤ B.toNat := by exact_mod_cast h2
  exact_mod_cast h3

end ParetoPeeling.HigherDim
