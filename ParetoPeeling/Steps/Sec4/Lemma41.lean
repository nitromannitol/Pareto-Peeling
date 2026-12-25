import ParetoPeeling.Statements.Section4

/-! # Steps of the proof of Lemma 4.1 (`lemma:convexity-and-efficient`)

The proof of Lemma 4.1 reads: `Ū ⊆ 𝒫(Ū)` by definition; since `Ū`
is compact and convex, `𝒫(Ū) ⊆ Ū` by Durier-Michelot [Corollary 4.1] (cited); since `U` is open and convex,
`int(Ū) = U`. It is split into two steps:

* `Lemma41InteriorHullStep` (in place of the cited `𝒫(Ū) ⊆ Ū`): for `C ⊆ ℝ²` compact and convex,
  `int(𝒫(C)) ⊆ int(C)`. Only interiors enter the conclusion `int(𝒫(Ū)) = U`, so this weaker inclusion suffices;
  it is condition (ii) of Corollary 2.1 (`Cor21Stmt`, `x ∈ int(𝒫(C)) ⟹ x ∈ int(conv(C)) = int(C)`), which
  follows from Theorem 2.1 (`Thm21DurierStmt`, cited, Durier-Michelot) and Proposition 2.3;
* `Lemma41InteriorClosureStep` ("since `U` is open and convex, `int(Ū) = U`").

`lemma41_of_steps` combines them with `Ū ⊆ 𝒫(Ū)` (`subset_paretoHull`) and the compactness of `Ū`
(`U` bounded).
-/

namespace ParetoPeeling

/-- **Step of Lemma 4.1** (replaces the cited inclusion `𝒫(Ū) ⊆ Ū` of Durier-Michelot [Corollary 4.1]
by its consequence on interiors): for every norm `φ` and every compact convex `C ⊆ ℝ²`, `int(𝒫(C)) ⊆ int(C)`. -/
def Lemma41InteriorHullStep : Prop :=
  ∀ (φ : PlanarNorm) (C : Set Plane), IsCompact C → Convex ℝ C → interior (paretoHull φ C) ⊆ interior C

/-- **Step of Lemma 4.1**: an open convex set `U ⊆ ℝ²` satisfies `int(Ū) = U`. -/
def Lemma41InteriorClosureStep : Prop :=
  ∀ U : Set Plane, IsOpen U → Convex ℝ U → interior (closure U) = U

/-- **Lemma 4.1** from its steps: `U = int(Ū) ⊆ int(𝒫(Ū))` since `Ū ⊆ 𝒫(Ū)`, and
`int(𝒫(Ū)) ⊆ int(Ū) = U` since `Ū` is compact (`U` bounded) and convex. -/
theorem lemma41_of_steps (hH : Lemma41InteriorHullStep) (hI : Lemma41InteriorClosureStep) :
    Lemma41ConvexEfficientStmt := by
  intro φ U hU hb hc
  have hcl := hI U hU hc
  apply le_antisymm
  · exact (hH φ (closure U) hb.isCompact_closure hc.closure).trans hcl.le
  · calc U = interior (closure U) := hcl.symm
      _ ⊆ interior (paretoHull φ (closure U)) := interior_mono (subset_paretoHull φ _)

end ParetoPeeling
