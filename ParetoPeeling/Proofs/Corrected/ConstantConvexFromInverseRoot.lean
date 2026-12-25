import ParetoPeeling.Proofs.Corrected.InverseRootExistence
import ParetoPeeling.Steps.Corrected.ConstantConvexDirichlet

/-! # Constant density as a case of inverse-root convexity -/

open MeasureTheory Filter Set

namespace ParetoPeeling

universe u

/-- The constant-density convergence theorem follows from Theorem R. -/
theorem thm11ConstantConvex_of_inverseRoot (hI : LongestChainBoxInput) :
    Thm11ConstantConvexStmt.{u} := by
  intro φ U f hφ hU hUb _ hcomp hf hne hconv ⟨c, _, hfc⟩
  have hinv : ConvexOn ℝ U (fun x => (Real.sqrt (f x))⁻¹) :=
    (convexOn_const ((Real.sqrt c)⁻¹) hconv).congr (by
      intro x hx
      simp [hfc x hx])
  obtain ⟨w, hw, _, huniq, hlim⟩ :=
    thm11InverseRootConvex hI φ U f hφ hne hU hUb hconv hcomp hf hinv
  exact ⟨w, hw, huniq, hlim⟩

end ParetoPeeling
