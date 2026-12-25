import Mathlib

/-! # The plane and the notation of Section 1.7 (Notation and conventions)

Shared conventions for the whole formalization.

* The ambient space is `Plane := EuclideanSpace ℝ (Fin 2)`: `‖x‖` is the Euclidean norm, `⟪x, y⟫_ℝ` the Euclidean inner
  product, `Metric.closedBall x₀ r` the ball `B(x₀, r)` of the paper, `x 0, x 1` the coordinates `x₁, x₂`.
* A norm `φ` of the paper is a `PlanarNorm` (a seminorm on `Plane` vanishing only at `0`); it is a function `Plane → ℝ`
  distinct from the Euclidean norm.
-/

open scoped InnerProductSpace

namespace ParetoPeeling

/-- The Euclidean plane `ℝ²` with its standard orthonormal basis. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- The point `(a, b)` of the plane. -/
noncomputable def pt (a b : ℝ) : Plane := !₂[a, b]

@[simp] lemma pt_zero (a b : ℝ) : pt a b 0 = a := rfl
@[simp] lemma pt_one (a b : ℝ) : pt a b 1 = b := rfl

/-- `p^⊥ = (-p₂, p₁)`. -/
noncomputable def perp (p : Plane) : Plane := pt (-p 1) (p 0)

/-- The cross product `x × y = det (x | y) = x₁ y₂ - x₂ y₁`. -/
def cross (x y : Plane) : ℝ := x 0 * y 1 - x 1 * y 0

/-- The halfspace `H_q = {x | ⟨q, x⟩ ≥ 0}` (eq. `eq:halfspace-formula`). -/
def halfspace (q : Plane) : Set Plane := {x | 0 ≤ ⟪q, x⟫_ℝ}

/-- The closed rectangle `[x, y] = [x₁, y₁] × [x₂, y₂]` (paper eq. `eq:notation-for-squares`). -/
def rect (x y : Plane) : Set Plane := {z | x 0 ≤ z 0 ∧ z 0 ≤ y 0 ∧ x 1 ≤ z 1 ∧ z 1 ≤ y 1}

/-- `cone(C) = {a v | a ≥ 0, v ∈ C}`. -/
def coneOf (C : Set Plane) : Set Plane := {x | ∃ a : ℝ, 0 ≤ a ∧ ∃ v ∈ C, x = a • v}

/-- A norm `φ` on `ℝ²`: a seminorm that vanishes only at the origin. -/
structure PlanarNorm extends Seminorm ℝ Plane where
  eq_zero_of_map_eq_zero' : ∀ x, toFun x = 0 → x = 0

namespace PlanarNorm

instance : CoeFun PlanarNorm (fun _ => Plane → ℝ) := ⟨fun φ => φ.toSeminorm⟩

lemma eq_zero_of_map_eq_zero (φ : PlanarNorm) {x : Plane} (h : φ x = 0) : x = 0 :=
  φ.eq_zero_of_map_eq_zero' x h

end PlanarNorm

example (x : Plane) : cross x x = 0 := by unfold cross; ring
example (x : Plane) : ⟪x, perp x⟫_ℝ = 0 := by
  simp [perp, pt, EuclideanSpace.inner_eq_star_dotProduct, Fin.sum_univ_two, dotProduct]; ring

end ParetoPeeling
