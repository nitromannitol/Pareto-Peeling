import ParetoPeeling.Steps.Thm81.GeneratorOrderedBoxes

/-! A geometric-mean lower bound in cone generator coordinates. -/

open Set MeasureTheory
open scoped BigOperators

namespace ParetoPeeling.HigherDim

/-- Ordered boxes and homogeneity bound the shape below by a constant times the
geometric mean of the generator-coordinate widths. -/
theorem normalizedConeShape_ge_generator_geometric_mean {d : ℕ} (k : Fin d) (s : Bool)
    (g : (Fin d × Bool) → Space d → ℝ) (hg : HasNormalizedConeShapes g)
    (e : (Fin d → ℝ) ≃ₗ[ℝ] Space d)
    (he : ∀ z : Fin d → ℝ, 0 ≤ z → e z ∈ linfCone k s)
    (u : Fin d → ℝ) (hu : ∀ j, 0 < u j) :
    (∏ a, (u a / 3)) ^ ((d : ℝ)⁻¹) *
      (1 - Real.exp (-|LinearMap.det ((e.trans
        (WithLp.linearEquiv 2 ℝ (Fin d → ℝ))) :
        (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ))|)) ≤ g (k, s) (e u) := by
  let P : ℝ := ∏ a, (u a / 3)
  let R : ℝ := P ^ ((d : ℝ)⁻¹)
  have hP : 0 < P := Finset.prod_pos fun a _ => div_pos (hu a) (by norm_num)
  have hR : 0 < R := Real.rpow_pos_of_pos hP _
  have hd : (d : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (Fin.pos k))
  have hRpow : R ^ d = P := by
    dsimp [R]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hP.le, inv_mul_cancel₀ hd, Real.rpow_one]
  have hprod : (∏ a, ((R⁻¹ * u a) / 3)) = 1 := by
    simp_rw [mul_div_assoc, Finset.prod_mul_distrib]
    simp only [Finset.prod_const, Finset.card_fin]
    change R⁻¹ ^ d * P = 1
    rw [inv_pow, hRpow, inv_mul_cancel₀ hP.ne']
  have hq : e u ∈ linfCone k s := he u (fun a => (hu a).le)
  have h := normalizedConeShape_ge_generator_boxes (n := 1) k s g hg e he
    (fun a => R⁻¹ * u a) (fun a => mul_nonneg (inv_nonneg.mpr hR.le) (hu a).le)
    k (mul_pos (inv_pos.mpr hR) (hu k))
  have heq : e (fun a => R⁻¹ * u a) = R⁻¹ • e u := by
    rw [← map_smul]
    rfl
  simp only [Nat.cast_one, one_mul, hprod, mul_one] at h
  rw [heq, normalizedConeShape_smul k s g hg (e u) hq (inv_nonneg.mpr hR.le)] at h
  have := mul_le_mul_of_nonneg_left h hR.le
  rw [← mul_assoc, mul_inv_cancel₀ hR.ne', one_mul] at this
  exact this

/-- An invertible family of cone generators has a strictly positive constant
in the geometric-mean lower bound, uniformly over positive widths. -/
theorem exists_positive_generator_shape_lower_constant {d : ℕ} (k : Fin d) (s : Bool)
    (g : (Fin d × Bool) → Space d → ℝ) (hg : HasNormalizedConeShapes g)
    (e : (Fin d → ℝ) ≃ₗ[ℝ] Space d)
    (he : ∀ z : Fin d → ℝ, 0 ≤ z → e z ∈ linfCone k s) :
    ∃ c : ℝ, 0 < c ∧ ∀ u : Fin d → ℝ, (∀ j, 0 < u j) →
      c * (∏ a, (u a / 3)) ^ ((d : ℝ)⁻¹) ≤ g (k, s) (e u) := by
  let A := e.trans (WithLp.linearEquiv 2 ℝ (Fin d → ℝ))
  have hdet : LinearMap.det (A : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ)) ≠ 0 :=
    A.isUnit_det'.ne_zero
  refine ⟨1 - Real.exp (-|LinearMap.det (A : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ))|), ?_, ?_⟩
  · exact sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (abs_pos.mpr hdet)))
  · intro u hu
    simpa only [mul_comm] using normalizedConeShape_ge_generator_geometric_mean k s g hg e he u hu

end ParetoPeeling.HigherDim
