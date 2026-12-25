import ParetoPeeling.Statements.Section4

/-! # Steps of the proof of Proposition 4.5 (`prop:polyhedral-compatibility`)

The proof of Proposition 4.5 is split into two steps:

* `Prop45ConeStep` ("Since `U` is Pareto efficient, `x₀ ∉ int(𝒫(Ū))`. Accordingly, Theorem 2.1
  implies that there is a `p ∈ 𝒩*` such that `Ū ∩ (x₀ + int(Q_p)) = ∅`"): uses the polyhedral case of
  Theorem 2.1 (`Thm21DurierStmt`, cited, Durier-Michelot) for the compact set `Ū`;
* `Prop45SupportStep` ("This implies that `(x₀ + Q_p) ∩ Ū ⊆ ∂Ū`, hence `Q_p ∈ 𝒞(U, x₀)`"): for `U` open
  and `p ∈ 𝒩*`, the flat cone `Q_p` supports `U` at `x₀ ∈ ∂U` as soon as `Ū ∩ (x₀ + int(Q_p)) = ∅`.

`prop45_of_steps` takes `Q̃ = Q_p` in Definition 4.3 (`IsCompatible`), so that `Q_p ⊆ Q̃` holds trivially.
-/

open scoped Pointwise

namespace ParetoPeeling

/-- **Step of Proposition 4.5** (by Theorem 2.1): if `φ` is polyhedral and `U` is bounded, open and
Pareto efficient, then for every `x₀ ∈ ∂U` there is a `p ∈ 𝒩*` with `Ū ∩ (x₀ + int(Q_p)) = ∅`. -/
def Prop45ConeStep : Prop :=
  ∀ (φ : PlanarNorm) (U : Set Plane), φ.IsPolyhedral → Bornology.IsBounded U → IsOpen U →
    IsParetoEfficient φ U → ∀ x₀ ∈ frontier U,
      ∃ p ∈ φ.cornerSet, closure U ∩ (x₀ +ᵥ interior (φ.flatCone p)) = ∅

/-- **Step of Proposition 4.5**: if `U` is open, `x₀ ∈ ∂U`, `p ∈ 𝒩*` and
`Ū ∩ (x₀ + int(Q_p)) = ∅`, then `Q_p` supports `U` at `x₀`: `Q_p ∈ 𝒞(U, x₀)` (`supportingCones`).
-/
def Prop45SupportStep : Prop :=
  ∀ (φ : PlanarNorm) (U : Set Plane), IsOpen U → ∀ x₀ ∈ frontier U, ∀ p ∈ φ.cornerSet,
    closure U ∩ (x₀ +ᵥ interior (φ.flatCone p)) = ∅ → φ.flatCone p ∈ supportingCones U x₀

/-- **Proposition 4.5** from its steps: for `x₀ ∈ ∂U`, the cone `Q̃ = Q_p` given by
`Prop45ConeStep` lies in `𝒞(U, x₀)` by `Prop45SupportStep`, and `Q_p ⊆ Q̃`. -/
theorem prop45_of_steps (hC : Prop45ConeStep) (hS : Prop45SupportStep) :
    Prop45PolyhedralCompatibleStmt := by
  intro φ U hpoly hb hU hpe x₀ hx₀
  obtain ⟨p, hp, hempty⟩ := hC φ U hpoly hb hU hpe x₀ hx₀
  exact ⟨φ.flatCone p, hS φ U hU x₀ hx₀ p hp hempty, p, hp, subset_rfl⟩

end ParetoPeeling
