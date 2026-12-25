import ParetoPeeling.Steps.Sec3.HammersleyRankLocation

/-! # Interpolating a monotone velocity limit

A monotone positive-time trajectory with a linear velocity limit at integer
times has the same velocity limit at all real times.
-/

open Set MeasureTheory ProbabilityTheory Filter Topology
namespace ParetoPeeling

/-- A monotone trajectory's normalized integer-time limit extends to all
real times. -/
theorem tendsto_div_atTop_of_monotone_integer (f : ℝ → ℝ) (v : ℝ)
    (hmono : MonotoneOn f (Ioi 0))
    (hf : Tendsto (fun n : ℕ => f ((n : ℝ) + 1) / ((n : ℝ) + 1)) atTop (𝓝 v)) :
    Tendsto (fun t : ℝ => f t / t) atTop (𝓝 v) := by
  have hfloor : Tendsto (fun t : ℝ => ⌊t⌋₊) atTop atTop := tendsto_nat_floor_atTop
  have hfloor' : Tendsto (fun t : ℝ => ⌊t⌋₊ - 1) atTop atTop :=
    (Filter.tendsto_sub_atTop_nat 1).comp hfloor
  have hratio : Tendsto (fun t : ℝ => (⌊t⌋₊ : ℝ) / t) atTop (𝓝 1) := tendsto_nat_floor_div_atTop
  have hratio' : Tendsto (fun t : ℝ => ((⌊t⌋₊ : ℝ) + 1) / t) atTop (𝓝 1) := by
    have h := hratio.add (tendsto_inv_atTop_zero (𝕜 := ℝ))
    convert h using 1
    · funext t
      simp only [div_eq_mul_inv]
      ring
    · simp
  have hlo : Tendsto (fun t : ℝ =>
      (f (((⌊t⌋₊ - 1 : ℕ) : ℝ) + 1) / (((⌊t⌋₊ - 1 : ℕ) : ℝ) + 1)) *
        ((⌊t⌋₊ : ℝ) / t)) atTop (𝓝 v) := by
    simpa only [Function.comp_def, mul_one] using (hf.comp hfloor').mul hratio
  have hhi : Tendsto (fun t : ℝ =>
      (f ((⌊t⌋₊ : ℝ) + 1) / ((⌊t⌋₊ : ℝ) + 1)) *
        (((⌊t⌋₊ : ℝ) + 1) / t)) atTop (𝓝 v) := by
    simpa only [Function.comp_def, mul_one] using (hf.comp hfloor).mul hratio'
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    have htpos : 0 < t := by linarith
    have hm : 1 ≤ ⌊t⌋₊ := (Nat.one_le_floor_iff t).mpr ht
    have hmeq : (((⌊t⌋₊ - 1 : ℕ) : ℝ) + 1) = (⌊t⌋₊ : ℝ) := by
      exact_mod_cast Nat.sub_add_cancel hm
    have hmpos : 0 < (⌊t⌋₊ : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hm)
    have hft : f (⌊t⌋₊ : ℝ) ≤ f t := hmono hmpos htpos (Nat.floor_le htpos.le)
    rw [hmeq]
    have heq : f (⌊t⌋₊ : ℝ) / (⌊t⌋₊ : ℝ) * ((⌊t⌋₊ : ℝ) / t) = f (⌊t⌋₊ : ℝ) / t := by
      field_simp
    rw [heq]
    exact div_le_div_of_nonneg_right hft htpos.le
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    have htpos : 0 < t := by linarith
    have hmpos : 0 < (⌊t⌋₊ : ℝ) + 1 := by positivity
    have hft : f t ≤ f ((⌊t⌋₊ : ℝ) + 1) :=
      hmono htpos hmpos (Nat.lt_floor_add_one t).le
    have heq : f ((⌊t⌋₊ : ℝ) + 1) / ((⌊t⌋₊ : ℝ) + 1) *
        (((⌊t⌋₊ : ℝ) + 1) / t) = f ((⌊t⌋₊ : ℝ) + 1) / t := by
      field_simp
    rw [heq]
    exact div_le_div_of_nonneg_right hft htpos.le

/-- Integer-time velocity extends along any divergent sequence on which the
trajectory is sandwiched between adjacent integer values. -/
theorem tendsto_div_of_integer_sandwich (f : ℝ → ℝ) (v : ℝ) (t : ℕ → ℝ)
    (ht : Tendsto t atTop atTop)
    (hf : Tendsto (fun n : ℕ => f ((n : ℝ) + 1) / ((n : ℝ) + 1)) atTop (𝓝 v))
    (hs : ∀ᶠ n in atTop, f (⌊t n⌋₊ : ℝ) ≤ f (t n) ∧ f (t n) ≤ f ((⌊t n⌋₊ : ℝ) + 1)) :
    Tendsto (fun n => f (t n) / t n) atTop (𝓝 v) := by
  have hfloor : Tendsto (fun n => ⌊t n⌋₊) atTop atTop := tendsto_nat_floor_atTop.comp ht
  have hfloor' : Tendsto (fun n => ⌊t n⌋₊ - 1) atTop atTop :=
    (Filter.tendsto_sub_atTop_nat 1).comp hfloor
  have hratio : Tendsto (fun n => (⌊t n⌋₊ : ℝ) / t n) atTop (𝓝 1) :=
    tendsto_nat_floor_div_atTop.comp ht
  have hratio' : Tendsto (fun n => ((⌊t n⌋₊ : ℝ) + 1) / t n) atTop (𝓝 1) := by
    have h := hratio.add (tendsto_inv_atTop_zero.comp ht)
    convert h using 1
    · funext n
      simp only [div_eq_mul_inv, Function.comp_def]
      ring
    · simp
  have hlo : Tendsto (fun n =>
      (f (((⌊t n⌋₊ - 1 : ℕ) : ℝ) + 1) / (((⌊t n⌋₊ - 1 : ℕ) : ℝ) + 1)) *
        ((⌊t n⌋₊ : ℝ) / t n)) atTop (𝓝 v) := by
    simpa only [Function.comp_def, mul_one] using (hf.comp hfloor').mul hratio
  have hhi : Tendsto (fun n =>
      (f ((⌊t n⌋₊ : ℝ) + 1) / ((⌊t n⌋₊ : ℝ) + 1)) *
        (((⌊t n⌋₊ : ℝ) + 1) / t n)) atTop (𝓝 v) := by
    simpa only [Function.comp_def, mul_one] using (hf.comp hfloor).mul hratio'
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi
  · filter_upwards [ht.eventually (eventually_ge_atTop (1 : ℝ)), hs] with n hn hsand
    have htpos : 0 < t n := by linarith
    have hm : 1 ≤ ⌊t n⌋₊ := (Nat.one_le_floor_iff (t n)).mpr hn
    have hmeq : (((⌊t n⌋₊ - 1 : ℕ) : ℝ) + 1) = (⌊t n⌋₊ : ℝ) := by
      exact_mod_cast Nat.sub_add_cancel hm
    have hmpos : 0 < (⌊t n⌋₊ : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hm)
    rw [hmeq]
    have heq : f (⌊t n⌋₊ : ℝ) / (⌊t n⌋₊ : ℝ) * ((⌊t n⌋₊ : ℝ) / t n) = f (⌊t n⌋₊ : ℝ) / t n := by
      field_simp
    rw [heq]
    exact div_le_div_of_nonneg_right hsand.1 htpos.le
  · filter_upwards [ht.eventually (eventually_ge_atTop (1 : ℝ)), hs] with n hn hsand
    have htpos : 0 < t n := by linarith
    have hmpos : 0 < (⌊t n⌋₊ : ℝ) + 1 := by positivity
    have heq : f ((⌊t n⌋₊ : ℝ) + 1) / ((⌊t n⌋₊ : ℝ) + 1) *
        (((⌊t n⌋₊ : ℝ) + 1) / t n) = f ((⌊t n⌋₊ : ℝ) + 1) / t n := by
      field_simp
    rw [heq]
    exact div_le_div_of_nonneg_right hsand.2 htpos.le

/-- Along any deterministic sequence of times tending to infinity, the
canonical ranked discrepancy has the stationary velocity almost surely. -/
theorem IsPoissonPointProcess.ae_hammersleyRankLocation_velocity_sequence
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : Ω → Set Plane}
    (hZ : IsPoissonPointProcess P Z volume) (γ δ : ℝ) (hγ : 0 < γ) (hγδ : γ < δ)
    (t : ℕ → ℝ) (ht : Tendsto t atTop atTop) :
    ∀ᵐ ω ∂P, Tendsto (fun n => hammersleyRankLocation (Z ω) (t n) γ δ / t n)
      atTop (𝓝 (1 / (γ * δ))) := by
  have hbounds (n : ℕ) : ∀ᵐ ω ∂P, 1 ≤ t n →
      hammersleyRankLocation (Z ω) (⌊t n⌋₊ : ℝ) γ δ ≤ hammersleyRankLocation (Z ω) (t n) γ δ ∧
      hammersleyRankLocation (Z ω) (t n) γ δ ≤ hammersleyRankLocation (Z ω) ((⌊t n⌋₊ : ℝ) + 1) γ δ := by
    by_cases hn : 1 ≤ t n
    · have hfloor : 1 ≤ ⌊t n⌋₊ := (Nat.one_le_floor_iff (t n)).mpr hn
      have hfloorpos : 0 < (⌊t n⌋₊ : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hfloor)
      have htpos : 0 < t n := by linarith
      filter_upwards [hZ.ae_hammersleyRankLocation_mono (⌊t n⌋₊ : ℝ) (t n) γ δ
          hfloorpos (Nat.floor_le htpos.le) hγ hγδ,
        hZ.ae_hammersleyRankLocation_mono (t n) ((⌊t n⌋₊ : ℝ) + 1) γ δ
          htpos (Nat.lt_floor_add_one (t n)).le hγ hγδ] with ω h₁ h₂ _
      exact ⟨h₁, h₂⟩
    · exact Filter.Eventually.of_forall fun _ h => (hn h).elim
  filter_upwards [ae_all_iff.2 hbounds, hZ.ae_hammersleyRankLocation_velocity γ δ hγ hγδ] with ω hb hv
  apply tendsto_div_of_integer_sandwich (fun s => hammersleyRankLocation (Z ω) s γ δ)
    (1 / (γ * δ)) t ht hv
  filter_upwards [ht.eventually (eventually_ge_atTop (1 : ℝ))] with n hn
  exact hb n hn

end ParetoPeeling
