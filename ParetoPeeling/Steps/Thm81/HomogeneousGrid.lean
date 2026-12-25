import ParetoPeeling.Steps.Thm81.UnitGridChain

/-! Homogeneous Poisson chains on the unit grid. -/

open Set MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

namespace ParetoPeeling.HigherDim

/-- Each cell of the unit grid has the same finite homogeneous intensity. -/
theorem homogeneous_unitGridCell_mass {d n : ℕ} (a : Fin d → Fin (n + 1))
    (ρ : ℝ) (hρ : 0 ≤ ρ) :
    ((ENNReal.ofReal ρ • (volume : Measure (Space d))) (unitGridCell a)).toReal =
      ρ * ((n + 1 : ℝ)⁻¹) ^ d := by
  rw [Measure.smul_apply, volume_unitGridCell]
  have hi : 0 ≤ (n + 1 : ℝ)⁻¹ := inv_nonneg.mpr (by positivity)
  simp [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal, hρ, hi]

/-- The finite-grid Poisson chain bound at homogeneous intensity. -/
theorem poisson_homogeneous_unitGrid_chain_le {d r : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → Set (Space d)} (ρ : ℝ) (hρ : 0 ≤ ρ)
    (hX : IsPoissonPointProcess P X (ENNReal.ofReal ρ • volume)) (n : ℕ) :
    P.real {ω | ∃ x : Fin r → Space d, Function.Injective x ∧
      (∀ i, x i ∈ X ω ∩ unitGridCube d) ∧
      (∀ i j, i ≤ j → ∀ k, x i k ≤ x j k)} ≤
      ((Nat.multichoose (n + 1) r) ^ d : ℕ) *
        (ρ * ((n + 1 : ℝ)⁻¹) ^ d) ^ r +
      ((n + 1) ^ d : ℕ) * (ρ * ((n + 1 : ℝ)⁻¹) ^ d) ^ 2 := by
  apply poisson_unitGrid_chain_le hX n _ (mul_nonneg hρ (pow_nonneg (inv_nonneg.mpr (by positivity)) _))
  · intro a
    rw [Measure.smul_apply, volume_unitGridCell]
    exact lt_top_iff_ne_top.mpr (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top))
  · intro a
    exact homogeneous_unitGridCell_mass a ρ hρ

/-- A homogeneous grid bound in normalized factorial form. -/
theorem poisson_homogeneous_unitGrid_normalized_le {d r : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → Set (Space d)} (ρ : ℝ) (hρ : 0 ≤ ρ)
    (hX : IsPoissonPointProcess P X (ENNReal.ofReal ρ • volume)) (n : ℕ) :
    P.real {ω | ∃ x : Fin r → Space d, Function.Injective x ∧
      (∀ i, x i ∈ X ω ∩ unitGridCube d) ∧
      (∀ i j, i ≤ j → ∀ k, x i k ≤ x j k)} ≤
      ρ ^ r * (((1 + (r : ℝ) / (n + 1)) ^ r) / (r.factorial : ℝ)) ^ d +
      ρ ^ 2 * ((n + 1 : ℝ)⁻¹) ^ d := by
  have hn : (0 : ℝ) < n + 1 := by positivity
  have hb := multichoose_div_pow_le (n + 1) r (by omega)
  push_cast at hb
  have hb' : 0 ≤ (Nat.multichoose (n + 1) r : ℝ) / (n + 1 : ℝ) ^ r :=
    div_nonneg (Nat.cast_nonneg _) (pow_nonneg hn.le _)
  have hp := pow_le_pow_left₀ hb' hb d
  have hmain : ((Nat.multichoose (n + 1) r) ^ d : ℕ) *
      (ρ * ((n + 1 : ℝ)⁻¹) ^ d) ^ r =
      ρ ^ r * ((Nat.multichoose (n + 1) r : ℝ) / (n + 1 : ℝ) ^ r) ^ d := by
    push_cast
    simp only [div_eq_mul_inv, mul_pow, inv_pow, ← pow_mul]
    rw [Nat.mul_comm d r]
    ring
  have herr : ((n + 1) ^ d : ℕ) * (ρ * ((n + 1 : ℝ)⁻¹) ^ d) ^ 2 =
      ρ ^ 2 * ((n + 1 : ℝ)⁻¹) ^ d := by
    push_cast
    field_simp
    have hh : (1 + (n : ℝ))⁻¹ ^ d * (1 + (n : ℝ)) ^ d = 1 := by
      rw [← mul_pow, inv_mul_cancel₀ (by positivity)]
      simp
    linear_combination ρ ^ 2 * hh
  calc
    _ ≤ ((Nat.multichoose (n + 1) r) ^ d : ℕ) *
        (ρ * ((n + 1 : ℝ)⁻¹) ^ d) ^ r +
        ((n + 1) ^ d : ℕ) * (ρ * ((n + 1 : ℝ)⁻¹) ^ d) ^ 2 :=
      poisson_homogeneous_unitGrid_chain_le ρ hρ hX n
    _ ≤ _ := by
      rw [hmain, herr]
      gcongr

/-- The mesh limit gives the factorial upper tail for ordered Poisson chains
in the unit cube, in positive dimension. -/
theorem poisson_homogeneous_unitCube_chain_le {d r : ℕ} (hd : 0 < d) {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → Set (Space d)} (ρ : ℝ) (hρ : 0 ≤ ρ)
    (hX : IsPoissonPointProcess P X (ENNReal.ofReal ρ • volume)) :
    P.real {ω | ∃ x : Fin r → Space d, Function.Injective x ∧
      (∀ i, x i ∈ X ω ∩ unitGridCube d) ∧
      (∀ i j, i ≤ j → ∀ k, x i k ≤ x j k)} ≤
      ρ ^ r / (r.factorial : ℝ) ^ d := by
  have hi : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
    simpa only [one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat :
      Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0))
  have hq : Tendsto (fun n : ℕ => 1 + (r : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 1) := by
    simpa [div_eq_mul_inv] using tendsto_const_nhds.add (tendsto_const_nhds.mul hi)
  have hlim : Tendsto (fun n : ℕ =>
      ρ ^ r * (((1 + (r : ℝ) / (n + 1)) ^ r) / (r.factorial : ℝ)) ^ d +
        ρ ^ 2 * ((n + 1 : ℝ)⁻¹) ^ d) atTop
      (𝓝 (ρ ^ r / (r.factorial : ℝ) ^ d)) := by
    have h := ((tendsto_const_nhds (x := ρ ^ r)).mul (((hq.pow r).div_const (r.factorial : ℝ)).pow d)).add
      ((tendsto_const_nhds (x := ρ ^ 2)).mul (hi.pow d))
    simpa [Nat.ne_of_gt hd, div_eq_mul_inv, inv_pow] using h
  apply le_of_tendsto_of_tendsto tendsto_const_nhds hlim
  filter_upwards [] with n
  exact poisson_homogeneous_unitGrid_normalized_le ρ hρ hX n

end ParetoPeeling.HigherDim
