import ParetoPeeling.Steps.Sec2.Lemma23

/-! # Lemma 2.3 and Corollary 2.3: affine invariance of Pareto hull peeling (corrected forms)

Proofs of the two steps of `ParetoPeeling.Steps.Sec2.Lemma23` and the theorems

* `lemma23 : Lemma23AffineInvarianceStmt` — Lemma 2.3 (`lemma:affine-invariance`),
  corrected form `𝒫_L = 𝒫_{φ ∘ L⁻¹}`;
* `cor23 : Cor23AffineStmt` — Corollary 2.3 (`cor:affine_invariance`), corrected form.

Both are unconditional: the direct route `𝒫_{φ ∘ L⁻¹}(L(A)) = L(𝒫_φ(A))` from the definition of the Pareto hull
 replaces the printed transport of the cones of Theorem 2.1 (cited, Durier-Michelot), so no literature
input is used. The finiteness of `A` (a hypothesis of both statements) is not needed.
-/

namespace ParetoPeeling

/-- `(φ ∘ L⁻¹)(L(a) - z) = φ(a - L⁻¹(z))`. -/
lemma compLinearEquiv_symm_apply_sub (φ : PlanarNorm) (L : Plane ≃ₗ[ℝ] Plane) (a z : Plane) :
    φ.compLinearEquiv L.symm (L a - z) = φ (a - L.symm z) := by
  rw [PlanarNorm.compLinearEquiv_apply, map_sub, L.symm_apply_apply]

/-- **Equivariance of the Pareto hull** (`Lemma23HullStep`): `𝒫_{φ ∘ L⁻¹}(L(A)) = L(𝒫_φ(A))`, directly from the
definition: `y ↦ L(y)` is a bijection of the competitors and
`(φ ∘ L⁻¹)(L(a) - L(y)) = φ(a - y)`. -/
theorem lemma23HullStep : Lemma23HullStep := by
  intro φ A L
  ext z
  rw [show L '' paretoHull φ A = L.symm ⁻¹' paretoHull φ A from L.image_eq_preimage_symm _,
    Set.mem_preimage]
  constructor
  · intro h y hy
    obtain ⟨_, ⟨a, ha, rfl⟩, hlt⟩ := h (L y) fun h' => hy (by rw [← h', L.symm_apply_apply])
    refine ⟨a, ha, ?_⟩
    rwa [compLinearEquiv_symm_apply_sub, compLinearEquiv_symm_apply_sub, L.symm_apply_apply] at hlt
  · intro h y hy
    obtain ⟨a, ha, hlt⟩ := h (L.symm y) fun h' => hy (by rw [← L.apply_symm_apply y, h',
      L.apply_symm_apply])
    refine ⟨L a, ⟨a, ha, rfl⟩, ?_⟩
    rwa [compLinearEquiv_symm_apply_sub, compLinearEquiv_symm_apply_sub]

/-- **Interiors** (`Lemma23InteriorStep`): a bijective linear map of `ℝ²` (finite-dimensional) is a homeomorphism,
so `int(L(S)) = L(int(S))`. -/
theorem lemma23InteriorStep : Lemma23InteriorStep := by
  intro L S
  exact ((LinearEquiv.toContinuousLinearEquiv L).toHomeomorph.image_interior S).symm

/-- **Lemma 2.3** (`lemma:affine-invariance`), corrected form: for `A` finite and `L` bijective linear, `x ∈ int(𝒫(A)) ⟺ L(x) ∈ int(𝒫_{φ ∘ L⁻¹}(L(A)))`. -/
theorem lemma23 : Lemma23AffineInvarianceStmt :=
  lemma23_of_steps lemma23HullStep lemma23InteriorStep

/-- **Corollary 2.3** (`cor:affine_invariance`), corrected form: `h_A(x) = h_{L(A)}(L(x))`, `h_{L(A)}` being the height function for the norm `φ ∘ L⁻¹`. -/
theorem cor23 : Cor23AffineStmt :=
  cor23_of_steps lemma23HullStep lemma23InteriorStep

end ParetoPeeling
