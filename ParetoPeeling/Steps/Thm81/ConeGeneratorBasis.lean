import ParetoPeeling.Steps.Thm81.ConeInterior
import ParetoPeeling.Steps.Thm81.GeneratorSmallRatio
import ParetoPeeling.Steps.Thm81.ConeBoundaryReduction

/-! Cone-spanning generator systems for Hamiltonian boundary estimates. -/

open Set
open scoped BigOperators InnerProductSpace

namespace ParetoPeeling.HigherDim

/-- The signed supremum-norm cone has a nonempty interior. -/
theorem linfCone_interior_nonempty {d : ℕ} (k : Fin d) (s : Bool) :
    (interior (linfCone k s)).Nonempty := by
  let x : Space d := WithLp.toLp 2 (fun j => if j = k then (if s then 1 else -1) else 0)
  refine ⟨x, mem_interior_linfCone_of_strict k s x ?_ ?_⟩
  · dsimp [x]
    cases s <;> norm_num
  · intro j hj
    dsimp [x]
    cases s <;> simp [hj]

/-- Every signed supremum-norm cone spans the ambient space. -/
theorem linfCone_span_eq_top {d : ℕ} (k : Fin d) (s : Bool) :
    Submodule.span ℝ (linfCone k s) = ⊤ := by
  apply (Submodule.span ℝ (linfCone k s)).eq_top_of_nonempty_interior'
  obtain ⟨x, hx⟩ := linfCone_interior_nonempty k s
  refine ⟨x, interior_mono ?_ hx⟩
  exact Submodule.subset_span

/-- Every nonzero vector in the cone belongs to a basis whose vectors all
belong to the cone. -/
theorem exists_linfCone_basis_containing {d : ℕ} (k : Fin d) (s : Bool)
    (q : Space d) (hq : q ∈ linfCone k s) (hq0 : q ≠ 0) :
    ∃ b : Module.Basis (Fin d) ℝ (Space d),
      (∀ i, b i ∈ linfCone k s) ∧ ∃ j, b j = q := by
  classical
  have hi : LinearIndepOn ℝ id {q} := (linearIndepOn_singleton_iff ℝ).mpr hq0
  have hsub : {q} ⊆ linfCone k s := singleton_subset_iff.mpr hq
  have hspan : ⊤ ≤ Submodule.span ℝ (linfCone k s) := by rw [linfCone_span_eq_top]
  let b₀ := Module.Basis.extendLe hi hsub hspan
  letI : Finite (hi.extend hsub) := Module.Finite.finite_basis b₀
  letI : Fintype (hi.extend hsub) := Fintype.ofFinite _
  have hcard : Fintype.card (hi.extend hsub) = d := by
    rw [← Module.finrank_eq_card_basis b₀]
    exact finrank_euclideanSpace_fin
  let f := Fintype.equivFinOfCardEq hcard
  let b := b₀.reindex f
  refine ⟨b, ?_, ?_⟩
  · intro i
    apply Module.Basis.extendLe_subset hi hsub hspan
    exact ⟨f.symm i, by simp [b, b₀]⟩
  · have hqrange : q ∈ Set.range b₀ :=
      Module.Basis.subset_extendLe hi hsub hspan (Set.mem_singleton q)
    obtain ⟨i, hiq⟩ := hqrange
    exact ⟨f i, by simpa [b] using hiq⟩

/-- A nonzero cone vector extends to invertible generator coordinates mapping
the nonnegative orthant into the cone. -/
theorem exists_linfCone_generator_coordinates {d : ℕ} (k : Fin d) (s : Bool)
    (q : Space d) (hq : q ∈ linfCone k s) (hq0 : q ≠ 0) :
    ∃ (e : (Fin d → ℝ) ≃ₗ[ℝ] Space d) (j : Fin d),
      (∀ z : Fin d → ℝ, 0 ≤ z → e z ∈ linfCone k s) ∧
      e (fun a => if a = j then 3 else 0) = (3 : ℝ) • q := by
  classical
  obtain ⟨b, hb, j, hj⟩ := exists_linfCone_basis_containing k s q hq hq0
  refine ⟨b.equivFun.symm, j, ?_, ?_⟩
  · intro z hz
    rw [Module.Basis.equivFun_symm_apply]
    have hsum : ∀ t : Finset (Fin d), (∑ i ∈ t, z i • b i) ∈ linfCone k s := by
      intro t
      induction t using Finset.induction_on with
      | empty => simp [linfCone, linfNorm]
      | @insert i t hit ih =>
        rw [Finset.sum_insert hit]
        exact linfCone_add_mem k s (linfCone_smul_mem k s (hb i) (hz i)) ih
    exact hsum Finset.univ
  · rw [Module.Basis.equivFun_symm_apply]
    simp [hj]

/-- Positivity of the cone Hamiltonian forces strict dual pairing with every
nonzero cone vector. -/
theorem coneBoundaryVanishing_of_normalized_shapes {d : ℕ}
    (g : (Fin d × Bool) → Space d → ℝ) (hg : HasNormalizedConeShapes g) :
    ConeBoundaryVanishing g := by
  apply coneBoundaryVanishing_of_small_ratios g hg
  rintro ⟨k, s⟩ p q _ hq hq0 hpq
  obtain ⟨e, j, he, heq⟩ := exists_linfCone_generator_coordinates k s q hq hq0
  apply small_ratios_of_cone_generators k s g hg e he j p
  rw [heq, real_inner_smul_right, hpq, mul_zero]

/-- The cone-boundary input to the viscosity comparison theorem holds. -/
theorem thm81ConeBoundaryVanishing_holds : Thm81ConeBoundaryVanishing := by
  intro d _ g hg
  exact coneBoundaryVanishing_of_normalized_shapes g hg

end ParetoPeeling.HigherDim
