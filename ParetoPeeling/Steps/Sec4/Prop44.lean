import ParetoPeeling.Statements.Section4
import ParetoPeeling.Statements.Section6
import ParetoPeeling.Infra.HalfRelaxed
import ParetoPeeling.Steps.Sec7.Prop71

/-! # Reduction of Proposition 4.4 (`prop:supersolution`) to Propositions 6.1 and 7.1

Proposition 4.4 has no proof block: its proof is Proposition 6.1
(`prop:conditional-supersolution`: the supersolution property at contact points where
`H̄_φ(Dψ(x₀)) > 0`) together with Proposition 7.1 (`prop:degenerate-directions`: under
eq. `eq:linear-assumption`, `H̄_φ(Dψ(x₀)) > 0` at every contact point); the printed text says "Once this has been checked,
the proof of Proposition 4.4 will be complete".

Both propositions and Proposition 4.4 are stated for the `EReal`-valued `u_*` with `EReal` touching
(`TouchesFromBelowEReal`), so no real/`EReal` bridging is needed; the remaining part of
`IsViscositySupersolutionEReal`, `u_* ∈ LSC(U)`, is `lowerSemicontinuous_lowerHalfRelaxedLimit`
(`ParetoPeeling.Infra.HalfRelaxed`).

Main results:
* `prop44_of_prop61_prop71 : Prop61ConditionalSupersolutionStmt → Prop71DegenerateDirectionsStmt →
  Prop44SupersolutionStmt`;
* `prop44_of_prop61_lemmas`: the same from Proposition 6.1 and Lemmas 7.1, 7.2 (attained form, see
  `ParetoPeeling.Steps.Sec7.Prop71`) and 7.3, via `prop71_of_lemmas`.
-/

open MeasureTheory Filter Set

namespace ParetoPeeling

universe u

/-- **Proposition 4.4** (`prop:supersolution`) from
Proposition 6.1 (`Prop61ConditionalSupersolutionStmt`) and Proposition 7.1 (`Prop71DegenerateDirectionsStmt`): on
the intersection of their events of probability 1, `u_*` is lower semicontinuous
(`lowerSemicontinuous_lowerHalfRelaxedLimit`), and at a contact point `x₀ ∈ U` of a smooth `ψ` touching `u_*` from
below, Proposition 7.1 gives eq. `eq:supersolution-gradient-assumption` `H̄_φ(Dψ(x₀)) > 0`, whence
`H̄_φ(Dψ(x₀)) ≥ f(x₀)` by Proposition 6.1. -/
theorem prop44_of_prop61_prop71 (h61 : Prop61ConditionalSupersolutionStmt.{u})
    (h71 : Prop71DegenerateDirectionsStmt.{u}) : Prop44SupersolutionStmt.{u} := by
  intro φ U f hφ hU hUb hf Ω _ P _ X hX
  filter_upwards [h61 φ U f hU hUb hf Ω P X hX, h71 φ U f hφ hU hUb hf Ω P X hX] with ω h6 h7
  refine ⟨(lowerSemicontinuous_lowerHalfRelaxedLimit _).lowerSemicontinuousOn _, ?_⟩
  intro x₀ hx₀ ψ hψ htouch
  exact h6 x₀ hx₀ ψ hψ htouch (h7 x₀ hx₀ ψ hψ htouch)

/-- **Proposition 4.4** (`prop:supersolution`) from
Proposition 6.1 and Lemmas 7.1, 7.2 (attained form `Lemma72DualTwoExistsStmt`) and 7.3, through Proposition 7.1
(`prop71_of_lemmas`). -/
theorem prop44_of_prop61_lemmas (h61 : Prop61ConditionalSupersolutionStmt.{u})
    (h71 : Lemma71DualOneStmt.{u}) (h72 : Lemma72DualTwoExistsStmt.{u}) (h73 : Lemma73NonzeroStmt.{u}) :
    Prop44SupersolutionStmt.{u} :=
  prop44_of_prop61_prop71 h61 (prop71_of_lemmas h71 h72 h73)

end ParetoPeeling
