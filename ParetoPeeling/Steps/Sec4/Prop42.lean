import ParetoPeeling.Statements.Section4
import ParetoPeeling.Proofs.Sec4.Height

/-! # Proposition 4.2 (`prop:basic_boundary_condition`): `u_A = 0` off a Pareto efficient `U`.

The printed proof: `A ⊆ Ū` and the monotonicity of the Pareto hull (eq. `eq:monotonicity`) give
`int(E_1(A)) = int(𝒫(A)) ⊆ int(𝒫(Ū)) = U` (Pareto efficiency), and `u_A ≥ 1` exactly on `int(E_1(A))`.
The printed proof writes `E_1(A)` for `int(E_1(A))` twice; the argument
below is the corrected reading.
No literature input is used, and neither boundedness of `U`, openness of `U` nor finiteness of `A` is needed.

* `Prop42MonotonicityStep`: eq. `eq:monotonicity`; proved (`prop42MonotonicityStep`, from `paretoHull_mono`);
* `prop42_of_steps : Prop42MonotonicityStep → Prop42BasicBoundaryStmt`;
* `prop42 : Prop42BasicBoundaryStmt` (unconditional).
-/

namespace ParetoPeeling

/-- **Step of Proposition 4.2**: the monotonicity of the Pareto hull, `𝒫(A) ⊆ 𝒫(B)` if `A ⊆ B`
(eq. `eq:monotonicity`). -/
def Prop42MonotonicityStep : Prop :=
  ∀ (φ : PlanarNorm) (A B : Set Plane), A ⊆ B → paretoHull φ A ⊆ paretoHull φ B

/-- `Prop42MonotonicityStep` holds (`paretoHull_mono`, directly from the definition of `𝒫`). -/
theorem prop42MonotonicityStep : Prop42MonotonicityStep :=
  fun φ _ _ h => paretoHull_mono φ h

/-- **Proposition 4.2** (`prop:basic_boundary_condition`) from its step: for `x ∉ U = int(𝒫(Ū))`,
`x ∉ int(𝒫(A)) ⊆ int(𝒫(Ū))`, so `u_A(x) = 0`. -/
theorem prop42_of_steps (hmono : Prop42MonotonicityStep) : Prop42BasicBoundaryStmt := by
  intro φ U _ _ hU A _ hAU x hx
  apply height_eq_zero_of_not_mem_interior
  intro hxA
  apply hx
  rw [← hU]
  exact interior_mono (hmono φ A (closure U) hAU) hxA

/-- **Proposition 4.2** (`prop:basic_boundary_condition`): if `U` is
bounded, open and Pareto efficient and `A ⊆ Ū` is finite, then `u_A = 0` in `ℝ² \ U`. Unconditional. -/
theorem prop42 : Prop42BasicBoundaryStmt :=
  prop42_of_steps prop42MonotonicityStep

end ParetoPeeling
