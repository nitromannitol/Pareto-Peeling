import ParetoPeeling.Steps.Thm81.GeneratorShapeLower

/-! An anisotropic lower bound in cone generator coordinates. -/

open Set MeasureTheory
open scoped BigOperators

namespace ParetoPeeling.HigherDim

/-- Strictly positive coordinates in an invertible cone generator system map
to the cone interior. -/
theorem generator_coordinates_mem_interior {d : ℕ} (K : Set (Space d))
    (e : (Fin d → ℝ) ≃ₗ[ℝ] Space d)
    (he : ∀ z : Fin d → ℝ, 0 ≤ z → e z ∈ K)
    (u : Fin d → ℝ) (hu : ∀ j, 0 < u j) : e u ∈ interior K := by
  let U : Set (Fin d → ℝ) := {z | ∀ j, 0 < z j}
  have hU : IsOpen U := by
    have hUeq : U = ⋂ j : Fin d, {z : Fin d → ℝ | 0 < z j} := by
      ext z
      simp [U]
    rw [hUeq]
    exact isOpen_iInter_of_finite fun j => isOpen_Ioi.preimage (continuous_apply j)
  have himage : IsOpen (e '' U) := e.toContinuousLinearEquiv.toHomeomorph.isOpenMap _ hU
  apply mem_interior_iff_mem_nhds.mpr
  apply Filter.mem_of_superset (himage.mem_nhds ⟨u, hu, rfl⟩)
  rintro _ ⟨z, hz, rfl⟩
  exact he z (fun j => (hz j).le)

/-- A distinguished generator can be kept fixed while all other generator
coordinates shrink, with the shape bounded below by the corresponding power. -/
theorem exists_anisotropic_generator_shape_lower {d : ℕ} (k : Fin d) (s : Bool)
    (g : (Fin d × Bool) → Space d → ℝ) (hg : HasNormalizedConeShapes g)
    (e : (Fin d → ℝ) ≃ₗ[ℝ] Space d)
    (he : ∀ z : Fin d → ℝ, 0 ≤ z → e z ∈ linfCone k s)
    (j : Fin d) :
    ∃ c : ℝ, 0 < c ∧ ∀ ε : ℝ, 0 < ε →
      c * ε ^ (((d - 1 : ℕ) : ℝ) * (d : ℝ)⁻¹) ≤
        g (k, s) (e (fun a => if a = j then 3 else 3 * ε)) := by
  obtain ⟨c, hc, hbound⟩ := exists_positive_generator_shape_lower_constant k s g hg e he
  refine ⟨c, hc, ?_⟩
  intro ε hε
  let u : Fin d → ℝ := fun a => if a = j then 3 else 3 * ε
  have hu : ∀ a, 0 < u a := by
    intro a
    dsimp [u]
    split_ifs <;> positivity
  have hprod : (∏ a, u a / 3) = ε ^ (d - 1) := by
    rw [← Finset.mul_prod_erase Finset.univ (fun a => u a / 3) (Finset.mem_univ j)]
    have heq : ∏ a ∈ Finset.univ.erase j, u a / 3 = ε ^ (d - 1) := by
      calc
        _ = ∏ _a ∈ Finset.univ.erase j, ε := by
          apply Finset.prod_congr rfl
          intro a ha
          have haj : a ≠ j := (Finset.mem_erase.mp ha).1
          simp [u, haj]
        _ = ε ^ (d - 1) := by simp
    rw [heq]
    simp [u]
  have h := hbound u hu
  rw [hprod, ← Real.rpow_natCast, ← Real.rpow_mul hε.le] at h
  exact h

end ParetoPeeling.HigherDim
