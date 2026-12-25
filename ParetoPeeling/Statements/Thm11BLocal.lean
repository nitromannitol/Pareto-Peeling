import ParetoPeeling.Statements.Thm11General

/-! # Theorem B with local factors (successor of `Thm11ProductDensityStmt`)

Successor of Theorem B of `Statements/Thm11General.lean`: the factors `α`, `β`
are bounded, positive and continuous only on the bounded open coordinate intervals
`Ioo a₁ a₂`, `Ioo b₁ b₂` containing the domain `U`; the primitives are taken from base points
`s`, `t` inside the intervals (the base point `0` of the original statement is the case
`s = t = 0` when `0` lies in the intervals); `U` is an open nonempty subset of the box whose image
`T(U)` under the mass-coordinate map is convex. No global positivity, continuity, boundedness or
surjectivity is assumed, and no positive lower bound of the density on the closure is claimed:
admissibility of the density (`IsAdmissibleDensity U f`) is a conclusion.
-/

open MeasureTheory Filter Set

namespace ParetoPeeling

universe u

/-- Theorem B with local factors. -/
def Thm11ProductDensityLocalStmt : Prop :=
  ∀ (φ : PlanarNorm) (α β : ℝ → ℝ) (a₁ a₂ b₁ b₂ s t : ℝ) (U : Set Plane) (c : ℝ),
    (∀ x : Plane, φ x = |x 0| + |x 1|) →
    s ∈ Ioo a₁ a₂ → t ∈ Ioo b₁ b₂ →
    ContinuousOn α (Ioo a₁ a₂) → ContinuousOn β (Ioo b₁ b₂) →
    (∀ r ∈ Ioo a₁ a₂, 0 < α r) → (∀ r ∈ Ioo b₁ b₂, 0 < β r) →
    (∃ M : ℝ, ∀ r ∈ Ioo a₁ a₂, α r ≤ M) → (∃ M : ℝ, ∀ r ∈ Ioo b₁ b₂, β r ≤ M) →
    U.Nonempty → IsOpen U → (∀ x ∈ U, x 0 ∈ Ioo a₁ a₂ ∧ x 1 ∈ Ioo b₁ b₂) → 0 < c →
    let T : Plane → Plane := fun x => pt (intervalIntegral α s (x 0) volume)
      (intervalIntegral β t (x 1) volume)
    Convex ℝ (T '' U) →
    let D := T '' U
    let f : Plane → ℝ := fun x => c * α (x 0) * β (x 1)
    let w : Plane → ℝ := fun x => Real.sqrt c * sInf ((fun p : Plane =>
      (sSup ((fun y : Plane => inner ℝ p y) '' closure D) - inner ℝ p (T x)) /
        Real.sqrt (φ.effHamiltonian p)) '' {p | 0 < φ.effHamiltonian p})
    Bornology.IsBounded U ∧ IsParetoEfficient φ U ∧ IsCompatible φ U ∧
      IsAdmissibleDensity U f ∧
      IsViscositySolutionDirichlet φ.effHamiltonian f U w ∧
      (∀ v : Plane → ℝ, IsViscositySolutionDirichlet φ.effHamiltonian f U v →
        EqOn v w (closure U)) ∧
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (X : ℕ → Ω → Set Plane),
        (∀ n : ℕ, IsPoissonPointProcess P (X n)
          (poissonIntensity U fun x => (n : ℝ) * f x)) →
        ∀ᵐ ω ∂P, TendstoUniformlyOn (fun n => rescaledHeight φ n (X n ω)) w atTop (closure U)

end ParetoPeeling
