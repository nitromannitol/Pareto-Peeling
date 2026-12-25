import ParetoPeeling.Steps.Corrected.ConstantConvexShiftedBound

/-! # Supporting-line estimate at a limit point -/

open MeasureTheory Filter Set
open scoped ENNReal Pointwise InnerProductSpace Topology

namespace ParetoPeeling

universe u

/-- Passing the shifted simplex vertex to its limit gives the supporting-line
height bound, simultaneously for all convergent sequences. -/
theorem ae_constant_convergent_height_bound (hI : LongestChainBoxInput)
    (φ : PlanarNorm) (U : Set Plane) (f : Plane → ℝ) (hU : IsOpen U)
    (hUb : Bornology.IsBounded U) (hf : IsAdmissibleDensity U f)
    (c : ℝ) (hc : 0 < c) (hconst : ∀ x ∈ U, f x = c)
    (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → Set Plane)
    (hX : ∀ n, IsPoissonPointProcess P (X n)
      (poissonIntensity U fun x => (n : ℝ) * f x)) :
    ∀ᵐ ω ∂P, ∀ p ∈ φ.cornerSet, ∀ ξ x : Plane, ∀ y : ℕ → Plane,
      0 < ⟪ξ, φ.flatW p⟫_ℝ → 0 < ⟪ξ, φ.flatV p⟫_ℝ →
      0 ≤ constantConvexSupport (closure U) ξ - ⟪ξ, x⟫_ℝ →
      Tendsto y atTop (𝓝 x) →
      limsup (fun n : ℕ => (height φ (X n ω) (y n) : ℝ≥0∞) /
          (n : ℝ≥0∞) ^ (1 / 2 : ℝ)) atTop ≤
        ENNReal.ofReal (Real.sqrt
          (cross (φ.flatW (-p)) (φ.flatV (-p)) * c /
            (⟪ξ, φ.flatW p⟫_ℝ * ⟪ξ, φ.flatV p⟫_ℝ)) *
              (constantConvexSupport (closure U) ξ - ⟪ξ, x⟫_ℝ)) := by
  filter_upwards [ae_constant_convergent_height_shifted_bound hI φ U f hU hUb hf c hc hconst Ω P X hX]
    with ω hω
  intro p hp ξ x y ha hb hd hy
  let M := cross (φ.flatW (-p)) (φ.flatV (-p)) * c
  let a := ⟪ξ, φ.flatW p⟫_ℝ
  let b := ⟪ξ, φ.flatV p⟫_ℝ
  let d := constantConvexSupport (closure U) ξ - ⟪ξ, x⟫_ℝ
  have hM : 0 ≤ M := (mul_pos ((φ.isFlatConeBasis_flatW_flatV
    (PlanarNorm.neg_mem_cornerSet_iff.mpr hp)).2.2.1) hc).le
  have hcont : Tendsto (fun t : ℝ => ENNReal.ofReal (Real.sqrt (M / (a * b)) *
      (d + t * (a + b)))) (𝓝[>] (0 : ℝ))
      (𝓝 (ENNReal.ofReal (Real.sqrt (M / (a * b)) * d))) := by
    have hc' : Continuous (fun t : ℝ => ENNReal.ofReal (Real.sqrt (M / (a * b)) *
        (d + t * (a + b)))) := ENNReal.continuous_ofReal.comp
          (continuous_const.mul (continuous_const.add (continuous_id.mul continuous_const)))
    simpa using (hc'.tendsto 0).mono_left nhdsWithin_le_nhds
  change _ ≤ ENNReal.ofReal (Real.sqrt (M / (a * b)) * d)
  apply ge_of_tendsto hcont
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : 0 < t := ht
  have hh : 0 < d + t * (a + b) := by dsimp [d, a, b] at *; nlinarith [mul_pos ht' (add_pos ha hb)]
  have hgap : constantConvexSupport (closure U) ξ -
      ⟪ξ, x - t • (φ.flatW p + φ.flatV p)⟫_ℝ = d + t * (a + b) := by
    dsimp [d, a, b]
    rw [inner_sub_right, real_inner_smul_right, inner_add_right]
    ring
  have hbound := hω p hp ξ x y ha hb hd hy t ht'
  dsimp only at hbound
  rw [hgap] at hbound
  change _ ≤ (ENNReal.ofReal M / ENNReal.ofReal (a / (d + t * (a + b)) *
    (b / (d + t * (a + b))))) ^ (1 / 2 : ℝ) at hbound
  refine hbound.trans ?_
  have hpos : 0 < a / (d + t * (a + b)) * (b / (d + t * (a + b))) :=
    mul_pos (div_pos ha hh) (div_pos hb hh)
  rw [← ENNReal.ofReal_div_of_pos hpos,
    ENNReal.ofReal_rpow_of_nonneg (div_nonneg hM hpos.le) (by norm_num)]
  apply le_of_eq
  congr 1
  rw [← Real.sqrt_eq_rpow,
    show M / (a / (d + t * (a + b)) * (b / (d + t * (a + b)))) =
      M / (a * b) * (d + t * (a + b)) ^ 2 by field_simp,
    Real.sqrt_mul (div_nonneg hM (mul_pos ha hb).le), Real.sqrt_sq hh.le]

end ParetoPeeling
