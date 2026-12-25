import ParetoPeeling.Infra.NormGeometry
import ParetoPeeling.Defs.Compatible

/-! # Corner-indexed flat cone geometry

The basis, flat cone, effective Hamiltonian, and compatibility predicate use
corner points as their index, without an off-corner default basis.
-/

open scoped InnerProductSpace

namespace ParetoPeeling
namespace PlanarNorm

variable (φ : PlanarNorm)

/-- The corner points of the dual unit ball. -/
abbrev Corner := {p : Plane // p ∈ φ.cornerSet}

/-- The oriented flat cone basis at a corner point. -/
noncomputable def cornerBasis (p : φ.Corner) : Plane × Plane :=
  Classical.choose (show ∃ wv : Plane × Plane, φ.IsFlatConeBasis p.1 wv.1 wv.2 from by
    obtain ⟨w, v, h⟩ := φ.exists_isFlatConeBasis p.2
    exact ⟨(w, v), h⟩)

theorem isFlatConeBasis_cornerBasis (p : φ.Corner) :
    φ.IsFlatConeBasis p.1 (φ.cornerBasis p).1 (φ.cornerBasis p).2 := by
  exact Classical.choose_spec (show ∃ wv : Plane × Plane, φ.IsFlatConeBasis p.1 wv.1 wv.2 from by
    obtain ⟨w, v, h⟩ := φ.exists_isFlatConeBasis p.2
    exact ⟨(w, v), h⟩)

theorem isFlatConeBasis_iff_eq_cornerBasis (p : φ.Corner) (w v : Plane) :
    φ.IsFlatConeBasis p.1 w v ↔ (w, v) = φ.cornerBasis p := by
  constructor
  · intro h
    obtain ⟨hw, hv⟩ := (φ.isFlatConeBasis_cornerBasis p).unique h
    exact Prod.ext hw hv
  · intro h
    have hw := congrArg Prod.fst h
    have hv := congrArg Prod.snd h
    dsimp only at hw hv
    rw [hw, hv]
    exact φ.isFlatConeBasis_cornerBasis p

theorem cornerBasis_eq_flatBasis (p : φ.Corner) :
    φ.cornerBasis p = φ.flatBasis p := by
  obtain ⟨hw, hv⟩ := (φ.isFlatConeBasis_flatW_flatV p.2).unique
    (φ.isFlatConeBasis_cornerBasis p)
  exact Prod.ext hw hv

/-- The flat cone indexed by a corner point. -/
def cornerFlatCone (p : φ.Corner) : Set Plane :=
  {x | ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧
    x = a • (φ.cornerBasis p).1 + b • (φ.cornerBasis p).2}

theorem cornerFlatCone_eq_flatCone (p : φ.Corner) :
    φ.cornerFlatCone p = φ.flatCone p := by
  simp only [cornerFlatCone, flatCone, cornerBasis_eq_flatBasis, flatW, flatV]

/-- The extended effective Hamiltonian with a corner-indexed supremum. -/
noncomputable def cornerEffHamiltonianE (ξ : Plane) : EReal :=
  max (⨆ p : φ.Corner,
    ((⟪ξ, (φ.cornerBasis p).2⟫_ℝ * ⟪ξ, (φ.cornerBasis p).1⟫_ℝ /
      |cross (φ.cornerBasis p).2 (φ.cornerBasis p).1| : ℝ) : EReal)) 0

/-- The real effective Hamiltonian with a corner-indexed supremum. -/
noncomputable def cornerEffHamiltonian (ξ : Plane) : ℝ :=
  (φ.cornerEffHamiltonianE ξ).toReal

theorem cornerEffHamiltonianE_eq (ξ : Plane) :
    φ.cornerEffHamiltonianE ξ = φ.effHamiltonianE ξ := by
  simp only [cornerEffHamiltonianE, effHamiltonianE, iSup_subtype,
    cornerBasis_eq_flatBasis, flatV, flatW]

theorem cornerEffHamiltonian_eq (ξ : Plane) :
    φ.cornerEffHamiltonian ξ = φ.effHamiltonian ξ := by
  rw [cornerEffHamiltonian, cornerEffHamiltonianE_eq, effHamiltonian]

end PlanarNorm

/-- Compatibility stated using flat cones indexed by corner points. -/
def IsCompatibleV2 (φ : PlanarNorm) (U : Set Plane) : Prop :=
  ∀ x₀ ∈ frontier U, ∃ Q ∈ supportingCones U x₀,
    ∃ p : φ.Corner, φ.cornerFlatCone p ⊆ Q

theorem isCompatibleV2_iff (φ : PlanarNorm) (U : Set Plane) :
    IsCompatibleV2 φ U ↔ IsCompatible φ U := by
  constructor
  · intro h x hx
    obtain ⟨Q, hQ, p, hp⟩ := h x hx
    exact ⟨Q, hQ, p.1, p.2, by simpa only [PlanarNorm.cornerFlatCone_eq_flatCone] using hp⟩
  · intro h x hx
    obtain ⟨Q, hQ, p, hp, hcone⟩ := h x hx
    exact ⟨Q, hQ, ⟨p, hp⟩, by simpa only [PlanarNorm.cornerFlatCone_eq_flatCone] using hcone⟩

end ParetoPeeling
