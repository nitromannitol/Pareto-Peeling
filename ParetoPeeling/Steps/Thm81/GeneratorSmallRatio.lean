import ParetoPeeling.Steps.Thm81.AnisotropicShapeLower
import ParetoPeeling.Steps.Thm81.ConeHamiltonianHomogeneity

/-! Small Hamiltonian ratios from a generator annihilated by a dual vector. -/

open Set
open scoped InnerProductSpace

namespace ParetoPeeling.HigherDim

/-- If a dual vector annihilates one member of an invertible cone generator
system, interior test points have arbitrarily small normalized pairings. -/
theorem small_ratios_of_cone_generators {d : ℕ} (k : Fin d) (s : Bool)
    (g : (Fin d × Bool) → Space d → ℝ) (hg : HasNormalizedConeShapes g)
    (e : (Fin d → ℝ) ≃ₗ[ℝ] Space d)
    (he : ∀ z : Fin d → ℝ, 0 ≤ z → e z ∈ linfCone k s)
    (j : Fin d) (p : Space d)
    (hp : ⟪p, e (fun a => if a = j then 3 else 0)⟫_ℝ = 0) :
    ∀ δ : ℝ, 0 < δ → ∃ z ∈ interior (linfCone k s),
      ⟪p, z⟫_ℝ / g (k, s) z < δ := by
  obtain ⟨c, hc, hbound⟩ := exists_anisotropic_generator_shape_lower k s g hg e he j
  intro δ hδ
  let A : ℝ := ⟪p, e (fun a => if a = j then 0 else 3)⟫_ℝ
  let t : ℝ := δ * c / (2 * (|A| + 1))
  have ht : 0 < t := by dsimp [t]; positivity
  have hd : (d : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (Fin.pos j))
  have hpow : (t ^ d) ^ (((d - 1 : ℕ) : ℝ) * (d : ℝ)⁻¹) = t ^ (d - 1) := by
    rw [← Real.rpow_natCast_mul ht.le, ← Real.rpow_natCast]
    congr 1
    field_simp
  let u : Fin d → ℝ := fun a => if a = j then 3 else 3 * t ^ d
  have hu : ∀ a, 0 < u a := by
    intro a
    dsimp [u]
    split_ifs <;> positivity
  have hz := generator_coordinates_mem_interior _ e he u hu
  have hlower : c * t ^ (d - 1) ≤ g (k, s) (e u) := by
    simpa only [u, hpow] using hbound (t ^ d) (pow_pos ht d)
  have hgpos : 0 < g (k, s) (e u) := lt_of_lt_of_le (mul_pos hc (pow_pos ht _)) hlower
  have hdecomp : u = (fun a => if a = j then 3 else 0) +
      (t ^ d) • (fun a => if a = j then 0 else 3) := by
    funext a
    dsimp [u]
    split_ifs <;> simp [mul_comm]
  have hpair : ⟪p, e u⟫_ℝ = t ^ d * A := by
    rw [hdecomp, map_add, map_smul, inner_add_right, real_inner_smul_right, hp, zero_add]
  have htA : t * A < δ * c := by
    have hden : 0 < 2 * (|A| + 1) := by positivity
    have ht_eq : t * (2 * (|A| + 1)) = δ * c := by
      dsimp [t]
      field_simp
    have hA : A ≤ |A| := le_abs_self A
    nlinarith [mul_pos ht (show 0 < |A| + 1 by positivity)]
  have hfac : t ^ d = t ^ (d - 1) * t := by
    have hdn : d - 1 + 1 = d := Nat.sub_add_cancel (Fin.pos j)
    conv_lhs => rw [← hdn, pow_succ]
  refine ⟨e u, hz, (div_lt_iff₀ hgpos).2 ?_⟩
  rw [hpair, hfac]
  have hstrict := mul_lt_mul_of_pos_left htA (pow_pos ht (d - 1))
  have hweak := mul_le_mul_of_nonneg_left hlower hδ.le
  nlinarith

/-- A dual vector orthogonal to a generator has zero cone Hamiltonian. -/
theorem coneHamiltonian_eq_zero_of_cone_generators {d : ℕ} (k : Fin d) (s : Bool)
    (g : (Fin d × Bool) → Space d → ℝ) (hg : HasNormalizedConeShapes g)
    (e : (Fin d → ℝ) ≃ₗ[ℝ] Space d)
    (he : ∀ z : Fin d → ℝ, 0 ≤ z → e z ∈ linfCone k s)
    (j : Fin d) (p : Space d) (hp : p ∈ dualCone (linfCone k s))
    (hzero : ⟪p, e (fun a => if a = j then 3 else 0)⟫_ℝ = 0) :
    coneHamiltonian (linfCone k s) (g (k, s)) p = 0 := by
  exact coneHamiltonian_eq_zero_of_ratio_small _ _ p hp (hg (k, s)).2.2.1
    (small_ratios_of_cone_generators k s g hg e he j p hzero)

end ParetoPeeling.HigherDim
