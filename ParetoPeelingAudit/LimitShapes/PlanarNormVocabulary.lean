import Mathlib

/-! Planar norms, flat cones, and the effective Hamiltonian. -/

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology InnerProductSpace Pointwise

universe u

namespace ParetoPeeling

/-! ## Planar norms and the effective Hamiltonian -/

abbrev Plane := EuclideanSpace ℝ (Fin 2)

def cross (x y : Plane) : ℝ := x 0 * y 1 - x 1 * y 0

structure PlanarNorm extends Seminorm ℝ Plane where
  eq_zero_of_map_eq_zero' : ∀ x, toFun x = 0 → x = 0

namespace PlanarNorm

instance : CoeFun PlanarNorm (fun _ => Plane → ℝ) := ⟨fun φ => φ.toSeminorm⟩

end PlanarNorm

def subdiff (g : Plane → ℝ) (p : Plane) : Set Plane :=
  {q | ∀ r, g p + ⟪q, r - p⟫_ℝ ≤ g r}

namespace PlanarNorm

variable (φ : PlanarNorm)

noncomputable def dualNorm (p : Plane) : ℝ :=
  sSup ((fun q : Plane => ⟪p, q⟫_ℝ / φ q) '' {q | q ≠ 0})

def cornerSet : Set Plane :=
  {p | φ.dualNorm p = 1 ∧ ¬ (subdiff φ.dualNorm p).Subsingleton}

def facetCone (p : Plane) : Set Plane :=
  {q | ⟪q, p⟫_ℝ = φ q}

def IsFlatConeBasis (p w v : Plane) : Prop :=
  ‖w‖ = 1 ∧ ‖v‖ = 1 ∧ 0 < cross w v ∧
    φ.facetCone p = {x | ∃ c d : ℝ, 0 ≤ c ∧ 0 ≤ d ∧ x = c • v - d • w}

noncomputable def flatBasis (p : Plane) : Plane × Plane :=
  open Classical in
  if h : ∃ wv : Plane × Plane, φ.IsFlatConeBasis p wv.1 wv.2 then h.choose else (0, 0)

noncomputable def flatW (p : Plane) : Plane := (φ.flatBasis p).1

noncomputable def flatV (p : Plane) : Plane := (φ.flatBasis p).2

def flatCone (p : Plane) : Set Plane :=
  {x | ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ x = a • φ.flatW p + b • φ.flatV p}

def HasBoundaryFacet : Prop :=
  ∃ a b : Plane, a ≠ b ∧ segment ℝ a b ⊆ {x | φ x = 1}

noncomputable def effHamiltonianE (ξ : Plane) : EReal :=
  max (⨆ p ∈ φ.cornerSet,
    ((⟪ξ, φ.flatV p⟫_ℝ * ⟪ξ, φ.flatW p⟫_ℝ / |cross (φ.flatV p) (φ.flatW p)| : ℝ) : EReal)) 0

noncomputable def effHamiltonian (ξ : Plane) : ℝ :=
  (φ.effHamiltonianE ξ).toReal

end PlanarNorm

end ParetoPeeling
