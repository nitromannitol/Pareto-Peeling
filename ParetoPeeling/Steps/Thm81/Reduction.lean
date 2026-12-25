import ParetoPeeling.Statements.Thm81Replacement

/-! Reduction of Theorem 8.1 to cone shape, Hamiltonian, comparison, and convergence.
The steps are hypotheses, not new axioms. -/

open MeasureTheory Filter Set
open scoped Topology

namespace ParetoPeeling.HigherDim

universe u

/-- Existence of the normalized shapes for the signed cones. -/
def Thm81ShapeStep : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∃ g : (Fin d × Bool) → Space d → ℝ, HasNormalizedConeShapes g

/-- Continuity, sign, symmetry and homogeneity of the Hamiltonian. -/
def Thm81HamiltonianStep : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ g : (Fin d × Bool) → Space d → ℝ,
    HasNormalizedConeShapes g → HasHamiltonianProperties (chainHamiltonian g)

/-- Existence and regularity of the least finite-witness supersolution. -/
def Thm81ComparisonStep : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ g : (Fin d × Bool) → Space d → ℝ,
    HasNormalizedConeShapes g → ∀ U : Set (Space d), IsOpen U → Bornology.IsBounded U →
      IsParetoEfficient linfNorm U → ∃ V : Space d → ℝ,
        IsPeelingSupersolution (chainHamiltonian g) U V ∧
        (∀ b, IsPeelingSupersolution (chainHamiltonian g) U b → ∀ x, V x ≤ b x) ∧
        Continuous V ∧ (∀ x ∈ U, 0 < V x)

/-- Uniform convergence to any least member of the finite-witness class. -/
def Thm81ConvergenceStep : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ g : (Fin d × Bool) → Space d → ℝ,
    HasNormalizedConeShapes g → ∀ U : Set (Space d), IsOpen U → Bornology.IsBounded U →
      IsParetoEfficient linfNorm U → ∀ V : Space d → ℝ,
        IsPeelingSupersolution (chainHamiltonian g) U V →
        (∀ b, IsPeelingSupersolution (chainHamiltonian g) U b → ∀ x, V x ≤ b x) →
        ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
          (X : ℕ → Ω → Set (Space d)),
          (∀ n : ℕ, 1 ≤ n → IsPoissonPointProcess P (X n) (poissonIntensity U n)) →
          ∀ᵐ ω ∂P, TendstoUniformlyOn
            (fun n => rescaledHeight linfNorm n (X n ω)) V atTop (closure U)

/-- The replacement follows from the four named steps. -/
theorem thm81Replacement_of_steps (hs : Thm81ShapeStep) (hh : Thm81HamiltonianStep)
    (hc : Thm81ComparisonStep) (hl : Thm81ConvergenceStep.{u}) :
    Thm81ReplacementStmt.{u} := by
  intro d hd
  obtain ⟨g, hg⟩ := hs d hd
  refine ⟨g, hg, hh d hd g hg, ?_⟩
  intro U hU hbounded hefficient
  obtain ⟨V, hV, hleast, hcont, hpos⟩ := hc d hd g hg U hU hbounded hefficient
  exact ⟨V, hV, hleast, hcont, hpos, hl d hd g hg U hU hbounded hefficient V hV hleast⟩

end ParetoPeeling.HigherDim
