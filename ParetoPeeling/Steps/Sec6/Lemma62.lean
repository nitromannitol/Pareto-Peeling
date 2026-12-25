import ParetoPeeling.Statements.Section6

/-! # Lemma 6.2: steps

Lemma 6.2 (`lemma:cone-reduction`). The printed proof of (i)
 has two parts:

1. "By construction of `φ_{Q_p}` and Theorem 2.1, there are points `y_1^±, y_2^±` for which
   eq. `eq:polyhedral_cone_condition` holds": `Lemma62FlattenedConeStep`. This is the "only if" direction of
   Theorem 2.1 for the parallelogram norm `φ_{Q_p}`; it is proved directly from the definition
   `eq:flattened-hull` (`ParetoPeeling.Proofs.Sec6.ConeReduction`): if `A ∩ (x + int K) = ∅` for one of the four
   cones `K = ±Q_p, ±𝒬_p` (spanned by `e_1, e_2 ∈ {±w_p, ±v_p}`, with `φ_{Q_p}(α e_1 + β e_2) = |α| + |β|`), then
   for every `t > 0` the point `x + (t/2)(e_1 + e_2)` is at least as close as `x + t (e_1 + e_2)` to every point
   of `A`, so `x + t (e_1 + e_2) ∉ 𝒫_{Q_p}(A)` and `x ∉ int(𝒫_{Q_p}(A))`.
2. "`x ∈ int(conv(A))` [Corollary 2.1] ... It remains to check the cone condition": `Lemma62ConeConditionStep`,
   eq. `eq:polyhedral_cone_condition` implies `x ∈ int(𝒫(A))`. It is proved from Theorem 2.1 for `φ`
   (`Thm21DurierStmt`): for every `p' ∈ 𝒩*` one of the four points lies in `x + int(Q_{p'})` (the case
   analysis, with its two cases swapped, see `ParetoPeeling.Statements.Section6`), and for every extreme
   point `q` one of them lies in `x + int(H_{q^⊥})` (this replaces the appeal to Corollary 2.1, whose proof uses
   Proposition 2.3).

Part (ii) of the lemma is `Lemma62ConeConditionStep` itself (the printed proof of (ii) goes through
`int(𝒫_{Q_p}(A))` and (i)). `lemma62_of_steps` assembles the two steps.
-/

open scoped Pointwise

namespace ParetoPeeling

/-- **Step of Lemma 6.2(i)** ("By construction of `φ_{Q_p}` and
Theorem 2.1, there are points `{y_1^±, y_2^±}` for which eq. `eq:polyhedral_cone_condition` holds"): for
`p ∈ 𝒩*`, `x ∈ int(𝒫_{Q_p}(A))` gives `y_1^± ∈ (x ± int(Q_p)) ∩ A` and `y_2^± ∈ (x ± int(𝒬_p)) ∩ A`. -/
def Lemma62FlattenedConeStep : Prop :=
  ∀ (φ : PlanarNorm) (A : Set Plane), ∀ p ∈ φ.cornerSet, ∀ x : Plane,
    x ∈ interior (φ.flattenedParetoHull p A) →
      ∃ y₁p y₁m y₂p y₂m : Plane,
        y₁p ∈ (x +ᵥ interior (φ.flatCone p)) ∩ A ∧ y₁m ∈ (x +ᵥ -interior (φ.flatCone p)) ∩ A ∧
        y₂p ∈ (x +ᵥ interior (φ.facetCone p)) ∩ A ∧ y₂m ∈ (x +ᵥ -interior (φ.facetCone p)) ∩ A

/-- **Step of Lemma 6.2** (the cone condition): for `A` finite and
`p ∈ 𝒩*`, eq. `eq:polyhedral_cone_condition` implies `x ∈ int(𝒫(A))`. This is Lemma 6.2(ii). -/
def Lemma62ConeConditionStep : Prop :=
  ∀ (φ : PlanarNorm) (A : Set Plane), A.Finite → ∀ x : Plane, ∀ p ∈ φ.cornerSet,
    (∃ y₁p y₁m y₂p y₂m : Plane,
      y₁p ∈ (x +ᵥ interior (φ.flatCone p)) ∩ A ∧ y₁m ∈ (x +ᵥ -interior (φ.flatCone p)) ∩ A ∧
      y₂p ∈ (x +ᵥ interior (φ.facetCone p)) ∩ A ∧ y₂m ∈ (x +ᵥ -interior (φ.facetCone p)) ∩ A) →
    x ∈ interior (paretoHull φ A)

/-- **Lemma 6.2** from its steps. -/
theorem lemma62_of_steps (hF : Lemma62FlattenedConeStep) (hC : Lemma62ConeConditionStep) :
    Lemma62ConeReductionStmt := fun φ A hA =>
  ⟨fun p hp x hx => hC φ A hA x p hp (hF φ A p hp x hx), fun x p hp h => hC φ A hA x p hp h⟩

end ParetoPeeling
