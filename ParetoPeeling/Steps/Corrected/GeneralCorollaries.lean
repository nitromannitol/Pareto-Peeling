import ParetoPeeling.Steps.Corrected.GeneralIdentification
import ParetoPeeling.Proofs.Sec4.Geometry
import ParetoPeeling.Proofs.Sec2.Durier

/-! # Reduction of inverse-root density identification -/

open MeasureTheory Filter Set

namespace ParetoPeeling

universe u

/-- On a bounded open convex domain, a Dirichlet solution with convex positive
superlevels is the almost sure uniform peeling limit. This isolates the
quasiconcave-envelope and existence work needed for Theorem R. -/
theorem inverseRootConvex_conclusion_of_solution
    (hI : LongestChainBoxInput) (φ : PlanarNorm) (U : Set Plane) (f w : Plane → ℝ)
    (hφ : φ.HasBoundaryFacet) (hU : IsOpen U) (hUb : Bornology.IsBounded U)
    (hconv : Convex ℝ U) (hcomp : IsCompatible φ U) (hf : IsAdmissibleDensity U f)
    (hw : IsViscositySolutionDirichlet φ.effHamiltonian f U w)
    (hlevels : ∀ t : ℝ, 0 < t → Convex ℝ {x ∈ closure U | t ≤ w x}) :
    (∀ v : Plane → ℝ, IsViscositySolutionDirichlet φ.effHamiltonian f U v →
      EqOn v w (closure U)) ∧
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (X : ℕ → Ω → Set Plane),
      (∀ n : ℕ, IsPoissonPointProcess P (X n)
        (poissonIntensity U fun x => (n : ℝ) * f x)) →
      ∀ᵐ ω ∂P, TendstoUniformlyOn (fun n => rescaledHeight φ n (X n ω)) w atTop (closure U) := by
  obtain ⟨_, _, _, _, _, _, hunique, hlimit⟩ :=
    thm11QuasiconcaveIdentified hI φ U f w hφ hU hUb
      (lemma41 thm21 φ U hU hUb hconv) hcomp hf hw hlevels
  exact ⟨hunique, hlimit⟩

/-- The stochastic and uniqueness conclusions of Theorem R follow once the
deterministic Dirichlet problem has a solution with convex positive
superlevels. The remaining hypothesis is the quasiconcave-envelope step. -/
theorem thm11InverseRootConvex_of_exists_quasiconcave
    (hI : LongestChainBoxInput)
    (hex : ∀ (φ : PlanarNorm) (U : Set Plane) (f : Plane → ℝ),
      φ.HasBoundaryFacet → U.Nonempty → IsOpen U → Bornology.IsBounded U →
      Convex ℝ U → IsCompatible φ U → IsAdmissibleDensity U f →
      ConvexOn ℝ U (fun x => (Real.sqrt (f x))⁻¹) →
      ∃ w : Plane → ℝ, IsViscositySolutionDirichlet φ.effHamiltonian f U w ∧
        ∀ t : ℝ, 0 < t → Convex ℝ {x ∈ closure U | t ≤ w x}) :
    Thm11InverseRootConvexStmt.{u} := by
  intro φ U f hφ hne hU hUb hconv hcomp hf hinv
  obtain ⟨w, hw, hlevels⟩ := hex φ U f hφ hne hU hUb hconv hcomp hf hinv
  exact ⟨w, hw, hlevels,
    inverseRootConvex_conclusion_of_solution hI φ U f w hφ hU hUb hconv hcomp hf hw hlevels⟩

end ParetoPeeling
