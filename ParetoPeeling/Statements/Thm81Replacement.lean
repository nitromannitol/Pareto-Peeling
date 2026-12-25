import ParetoPeeling.Defs.HigherDim
import ParetoPeeling.Defs.NDS

/-! # Theorem 8.1: cone-chain normalization

Definitions for the replacement of the paper's Theorem 8.1, which is refuted as printed.
The shape function is a parameter until its unit-intensity expectation limit is established.
-/

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology InnerProductSpace

namespace ParetoPeeling.HigherDim

/-- The order induced by a cone. -/
def ConeLE {d : ℕ} (K : Set (Space d)) (x y : Space d) : Prop := y - x ∈ K

/-- Longest chain with respect to the cone order. -/
noncomputable def coneLongestChain {d : ℕ} (K A : Set (Space d)) : ℕ∞ :=
  ⨆ (C : Set (Space d)) (_ : C ⊆ A) (_ : IsChain (ConeLE K) C), C.encard

/-- The order interval from zero to `q`. -/
def coneInterval {d : ℕ} (K : Set (Space d)) (q : Space d) : Set (Space d) :=
  {x | x ∈ K ∧ q - x ∈ K}

/-- The unit-intensity expectation normalization of the cone-chain shape function. -/
def IsConeChainShape {d : ℕ} (K : Set (Space d)) (g : Space d → ℝ) : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (cloud : Ω → Set (Space d)), IsPoissonPointProcess P cloud (volume : Measure (Space d)) →
      ∀ q ∈ interior K, Tendsto
        (fun T : ℝ => (∫ ω, ((coneLongestChain K (cloud ω ∩ coneInterval K (T • q))).toNat : ℝ) ∂P) / T)
        atTop (𝓝 (g q))

/-- Dual cone with respect to the Euclidean scalar product. -/
def dualCone {d : ℕ} (K : Set (Space d)) : Set (Space d) :=
  {p | ∀ q ∈ K, 0 ≤ ⟪p, q⟫_ℝ}

/-- Cone Hamiltonian, with the normalization fixed by the chain shape. -/
noncomputable def coneHamiltonian {d : ℕ} (K : Set (Space d))
    (g : Space d → ℝ) (p : Space d) : ℝ :=
  by
    classical
    exact if p ∈ dualCone K then sInf {r | ∃ q ∈ interior K, r = ⟪p, q⟫_ℝ / g q} else 0

/-- The maximum of the `2d` signed-cone Hamiltonians to the `d`th power. -/
noncomputable def chainHamiltonian {d : ℕ} (g : (Fin d × Bool) → Space d → ℝ)
    (p : Space d) : ℝ :=
  sSup (Set.range fun ks : Fin d × Bool =>
    coneHamiltonian (linfCone ks.1 ks.2) (g ks) p ^ d)

/-- The finite-witness property (FW), including witnesses outside the domain. -/
def HasFiniteWitnessProperty {d : ℕ} (b : Space d → ℝ) : Prop :=
  ∀ F : Finset (Space d), F.Nonempty →
    ∀ x ∈ interior (paretoHull linfNorm (F : Set (Space d))), ∃ z ∈ F, b z ≤ b x

/-- The class `S_U` of lower semicontinuous viscosity supersolutions satisfying (FW). -/
def IsPeelingSupersolution {d : ℕ} (H : Space d → ℝ) (U : Set (Space d))
    (b : Space d → ℝ) : Prop :=
  (∃ C : ℝ, ∀ x, b x ≤ C) ∧ (∀ x, 0 ≤ b x) ∧ LowerSemicontinuous b ∧
    (∀ x ∉ U, b x = 0) ∧ IsViscositySupersolution H 1 U b ∧ HasFiniteWitnessProperty b

/-- Shape functions for all signed cones, including their zero boundary extensions. -/
def HasNormalizedConeShapes {d : ℕ} (g : (Fin d × Bool) → Space d → ℝ) : Prop :=
  ∀ ks, let K := linfCone ks.1 ks.2
    IsConeChainShape K (g ks) ∧ ContinuousOn (g ks) K ∧
      (∀ q ∈ interior K, 0 < g ks q) ∧ (∀ q ∈ frontier K, g ks q = 0)

/-- The properties asserted of the normalized Hamiltonian. -/
def HasHamiltonianProperties {d : ℕ} (H : Space d → ℝ) : Prop :=
  Continuous H ∧ (∀ p, 0 ≤ H p) ∧ (∀ p, H (-p) = H p) ∧
    ∀ (t : ℝ), 0 ≤ t → ∀ p, H (t • p) = t ^ d * H p

universe u

/-- The replacement of Theorem 8.1, with the chain limits and all its conclusions. -/
def Thm81ReplacementStmt : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∃ g : (Fin d × Bool) → Space d → ℝ,
    HasNormalizedConeShapes g ∧ HasHamiltonianProperties (chainHamiltonian g) ∧
    ∀ U : Set (Space d), IsOpen U → Bornology.IsBounded U →
      IsParetoEfficient linfNorm U →
      ∃ V : Space d → ℝ, IsPeelingSupersolution (chainHamiltonian g) U V ∧
        (∀ b, IsPeelingSupersolution (chainHamiltonian g) U b → ∀ x, V x ≤ b x) ∧
        Continuous V ∧ (∀ x ∈ U, 0 < V x) ∧
        ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
          (X : ℕ → Ω → Set (Space d)),
          (∀ n : ℕ, 1 ≤ n → IsPoissonPointProcess P (X n) (poissonIntensity U n)) →
          ∀ᵐ ω ∂P, TendstoUniformlyOn
            (fun n => rescaledHeight linfNorm n (X n ω)) V atTop (closure U)

end ParetoPeeling.HigherDim
