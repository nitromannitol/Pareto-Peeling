import ParetoPeeling.Statements.Section2

/-! # Steps of the proofs of Lemma 2.3 (`lemma:affine-invariance`) and Corollary 2.3 (`cor:affine_invariance`)

Lemma 2.3 and Corollary 2.3 are taken in their corrected forms: the Pareto hull `𝒫_L` and the
height function `h_{L(A)}` are those of the norm `φ ∘ L⁻¹` (`PlanarNorm.compLinearEquiv φ L.symm`).

The printed proof of Lemma 2.3 transports the cones of
Theorem 2.1 (`thm:cone_efficient`, cited, Durier-Michelot) by `L`. The decomposition below uses instead the direct route
from the definition of the Pareto hull, which needs no Theorem 2.1:

* `Lemma23HullStep` (equivariance of the Pareto hull): `𝒫_{φ ∘ L⁻¹}(L(A)) = L(𝒫_φ(A))`, since
  `(φ ∘ L⁻¹)(L(a) - L(y)) = φ(a - y)` for all `a, y`;
* `Lemma23InteriorStep`: a bijective linear map of `ℝ²` is a homeomorphism, so `int(L(S)) = L(int(S))`.

`lemma23_of_steps` combines them (`L(x) ∈ L(S) ↔ x ∈ S`, `L` being injective). For Corollary 2.3 (no printed
proof), `cor23_of_steps` transports the peeling `E_k` by induction on `k`,
`E_k^{φ ∘ L⁻¹}(L(A)) = L(E_k^φ(A))` (`peel_compLinearEquiv_symm_of_steps`), and then the height function
`u_A(x) = #{k ≥ 1 | x ∈ int(E_k(A))}` (eq. `eq:height`). Neither step uses the finiteness of `A`.
-/

namespace ParetoPeeling

/-- **Step of Lemma 2.3** (direct route from the definition of `𝒫`, in
place of the transport of the cones of Theorem 2.1): for every norm `φ`, every `A ⊆ ℝ²` and every
bijective linear map `L`, `𝒫_{φ ∘ L⁻¹}(L(A)) = L(𝒫_φ(A))`. -/
def Lemma23HullStep : Prop :=
  ∀ (φ : PlanarNorm) (A : Set Plane) (L : Plane ≃ₗ[ℝ] Plane),
    paretoHull (φ.compLinearEquiv L.symm) (L '' A) = L '' paretoHull φ A

/-- **Step of Lemma 2.3** ("`L(q_Q) ∈ int(L(Q))`"): a bijective linear map `L` of `ℝ²` commutes with
the interior, `int(L(S)) = L(int(S))`. -/
def Lemma23InteriorStep : Prop :=
  ∀ (L : Plane ≃ₗ[ℝ] Plane) (S : Set Plane), interior (L '' S) = L '' interior S

/-- **Lemma 2.3** (corrected form) from its steps: `int(𝒫_{φ ∘ L⁻¹}(L(A))) = L(int(𝒫_φ(A)))`, and
`L(x) ∈ L(S) ↔ x ∈ S`. -/
theorem lemma23_of_steps (hH : Lemma23HullStep) (hI : Lemma23InteriorStep) :
    Lemma23AffineInvarianceStmt := by
  intro φ A _ L x
  rw [hH φ A L, hI L, L.injective.mem_set_image]

/-- Transport of the peeling by the steps of Lemma 2.3:
`E_k^{φ ∘ L⁻¹}(L(A)) = L(E_k^φ(A))` for every `k` (with the convention `E_0 = ℝ²` of `peel`). -/
theorem peel_compLinearEquiv_symm_of_steps (hH : Lemma23HullStep) (hI : Lemma23InteriorStep)
    (φ : PlanarNorm) (A : Set Plane) (L : Plane ≃ₗ[ℝ] Plane) (k : ℕ) :
    peel (φ.compLinearEquiv L.symm) (L '' A) k = L '' peel φ A k := by
  induction k with
  | zero => simp [Set.image_univ_of_surjective L.surjective]
  | succ k ih => rw [peel_succ, peel_succ, ih, hI L, ← Set.image_inter L.injective, hH φ _ L]

/-- **Corollary 2.3** (corrected form; no printed proof) from the steps of Lemma 2.3: the peelings are
transported by `L` (`peel_compLinearEquiv_symm_of_steps`), hence so are the sets `{k ≥ 1 | x ∈ int(E_k(A))}`
whose cardinalities are the heights (eq. `eq:height`). -/
theorem cor23_of_steps (hH : Lemma23HullStep) (hI : Lemma23InteriorStep) : Cor23AffineStmt := by
  intro φ A _ L x
  simp only [height, peel_compLinearEquiv_symm_of_steps hH hI, hI L, L.injective.mem_set_image]

end ParetoPeeling
