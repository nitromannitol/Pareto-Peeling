import ParetoPeeling.Steps.Thm81.Reduction
import ParetoPeeling.Proofs.Thm81.ComparisonBasic

/-! # Theorem 8.1 comparison step: named sub-steps and reduction

`Thm81ComparisonStep` asks for a least finite-witness supersolution `V`, which is continuous
and positive on `U`. The proof obtains `V` as the common value of the half-relaxed limits
`c ≤ a` of the Poisson heights.

Explicit inputs, each a named Prop with no proof here:
* `Thm81CompLimitPair`: the probabilistic half-relaxed pair `c ≤ a`, with `c ∈ S_U`
  and `a` satisfying the cone-gap upper test `ConeGapUpperTest`.
* `Thm81ConeBoundaryVanishing`: a positive cone Hamiltonian forces strict pairing on
  `K \ {0}` (positivity part of the cone Hamiltonian lemma; uses the shape lower bound).
* `Thm81CompCore`: the deterministic comparison of `a` with every member of `S_U`
  (the decrease lemma, inf-convolution and doubling argument).

The reduction `thm81Comparison_of_parts` is proved from these and from
`Thm81HamiltonianStep`. -/

open MeasureTheory Filter Set
open scoped InnerProductSpace Topology

namespace ParetoPeeling.HigherDim

/-- The cone-gap upper test (the cone-gap lemma). If a smooth `ψ`
touches `a` from above at `x ∈ U` with `a x > 0`, its gradient is strictly negative on a
signed cone `K \ {0}`, and `a` stays uniformly below `a x` on `x + K` away from `x`, then
`h_K(-Dψ(x))^d ≤ 1`. -/
def ConeGapUpperTest {d : ℕ} (g : (Fin d × Bool) → Space d → ℝ) (U : Set (Space d))
    (a : Space d → ℝ) : Prop :=
  ∀ x ∈ U, 0 < a x → ∀ ψ : Space d → ℝ, IsSmoothTestFunctionAt ψ x →
    (∃ r > 0, (∀ y ∈ Metric.closedBall x r, a y ≤ ψ y) ∧ ψ x = a x) →
    ∀ ks : Fin d × Bool,
      (∀ q ∈ linfCone ks.1 ks.2, q ≠ 0 → ⟪gradient ψ x, q⟫_ℝ < 0) →
      (∀ r > 0, ∃ η < a x, ∀ z ∈ closure U, z - x ∈ linfCone ks.1 ks.2 →
        r ≤ dist z x → a z ≤ η) →
      coneHamiltonian (linfCone ks.1 ks.2) (g ks) (-gradient ψ x) ^ d ≤ 1

/-- Boundary vanishing of one family of cone Hamiltonians: a positive value of
`coneHamiltonian K (g K) p` forces `⟪p, q⟫ > 0` on `K \ {0}` (the cone Hamiltonian lemma: `h_K > 0` exactly on `int K^*`). -/
def ConeBoundaryVanishing {d : ℕ} (g : (Fin d × Bool) → Space d → ℝ) : Prop :=
  ∀ ks : Fin d × Bool, ∀ p : Space d, 0 < coneHamiltonian (linfCone ks.1 ks.2) (g ks) p →
    ∀ q ∈ linfCone ks.1 ks.2, q ≠ 0 → 0 < ⟪p, q⟫_ℝ

/-- Named input `ConeBoundaryVanishing` for every normalized family in every dimension
`d ≥ 2`. -/
def Thm81ConeBoundaryVanishing : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ g : (Fin d × Bool) → Space d → ℝ, HasNormalizedConeShapes g →
    ConeBoundaryVanishing g

/-- Named probabilistic input (the lower viscosity lemma and the cone-gap lemma).
For unit-density Poisson clouds on one probability-one event,
the upper half-relaxed limit `a` of the rescaled heights is upper semicontinuous, bounded,
nonnegative and zero off `U`, dominates the lower half-relaxed limit `c`, which lies in
the class `S_U`, and satisfies the cone-gap upper test. -/
def Thm81CompLimitPair : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ g : (Fin d × Bool) → Space d → ℝ, HasNormalizedConeShapes g →
    ∀ U : Set (Space d), IsOpen U → Bornology.IsBounded U → IsParetoEfficient linfNorm U →
      ∃ a c : Space d → ℝ,
        UpperSemicontinuous a ∧ (∃ C, ∀ x, a x ≤ C) ∧ (∀ x, 0 ≤ a x) ∧
        (∀ x ∉ U, a x = 0) ∧ (∀ x, c x ≤ a x) ∧
        IsPeelingSupersolution (chainHamiltonian g) U c ∧ ConeGapUpperTest g U a

/-- Named deterministic core (the comparison with every
efficient-level supersolution): a bounded, nonnegative, upper semicontinuous function
vanishing off `U` with the cone-gap upper test lies below every member of `S_U`. The
argument uses the decrease lemma, the inf-convolution with its finite
witness, the doubled maximum and `ConeBoundaryVanishing`; `H` is even and degree `d`
homogeneous by `HasHamiltonianProperties`. -/
def Thm81CompCore : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ g : (Fin d × Bool) → Space d → ℝ, HasNormalizedConeShapes g →
    ConeBoundaryVanishing g → HasHamiltonianProperties (chainHamiltonian g) →
    ∀ U : Set (Space d), IsOpen U → Bornology.IsBounded U → IsParetoEfficient linfNorm U →
      ∀ a : Space d → ℝ, UpperSemicontinuous a → (∃ C, ∀ x, a x ≤ C) →
        (∀ x, 0 ≤ a x) → (∀ x ∉ U, a x = 0) → ConeGapUpperTest g U a →
        ∀ b, IsPeelingSupersolution (chainHamiltonian g) U b → ∀ x, a x ≤ b x

/-- The comparison step follows from the named inputs: `V := c` is the least member of
`S_U`, it equals `a` (so it is continuous), and it is positive on `U`. -/
theorem thm81Comparison_of_parts (hh : Thm81HamiltonianStep) (hL : Thm81ConeBoundaryVanishing)
    (hpair : Thm81CompLimitPair) (hcore : Thm81CompCore) : Thm81ComparisonStep := by
  intro d hd g hg U hU hbd hEff
  have hd0 : d ≠ 0 := by omega
  obtain ⟨a, c, hausc, hbdd, hnn, hzero, hca, hcS, hgap⟩ := hpair d hd g hg U hU hbd hEff
  have hH := hh d hd g hg
  have hleast : ∀ b, IsPeelingSupersolution (chainHamiltonian g) U b → ∀ x, a x ≤ b x :=
    hcore d hd g hg (hL d hd g hg) hH U hU hbd hEff a hausc hbdd hnn hzero hgap
  have hceq : c = a := funext fun x => le_antisymm (hca x) (hleast c hcS x)
  refine ⟨c, hcS, fun b hb x => (hca x).trans (hleast b hb x), ?_,
    fun x hx => isPeelingSupersolution_pos (hasHamiltonianProperties_zero hd0 hH) hcS hx⟩
  rw [continuous_iff_lower_upperSemicontinuous]
  refine ⟨hcS.2.2.1, ?_⟩
  rw [hceq]
  exact hausc

end ParetoPeeling.HigherDim
