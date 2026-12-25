import ParetoPeeling.Statements.Section6

/-! # Lemma 6.1: steps

Lemma 6.1 (`lemma:legendre-convex`) has no printed proof ("left to
the interested reader"). It is split into three steps:

* `Lemma61EpigraphConvexStep`: `h` is convex, i.e. its epigraph is convex; this is the concavity of the geometric
  mean `(a, b) ↦ √(ab)` on `[0, ∞)²`;
* `Lemma61TransformZeroStep`: for `(c, d) ∈ (-∞, 0]²` with `|cd| ≥ 1/4`, `h*(c, d) = 0`: by the arithmetic-geometric
  mean inequality `ca + db + √(ab) ≤ 0` on `[0, ∞)²`, with equality at `(a, b) = (0, 0)`;
* `Lemma61TransformTopStep`: otherwise `h*(c, d) = +∞`: if `c > 0` (or `d > 0`) along the ray `(t, 0)` (or `(0, t)`),
  and if `c, d ≤ 0`, `cd < 1/4`, along a ray `t (1, s²)` on which `ca + db + √(ab) = t (c + d s² + s)` with
  `c + d s² + s > 0`.

`lemma61_of_steps` assembles them into `Lemma61LegendreConvexStmt`.
-/

namespace ParetoPeeling

/-- **Step of Lemma 6.1** ("`h` is convex"): the epigraph
`{(x, t) | h(x) ≤ t}` of `h` (`legendreH`) is convex. -/
def Lemma61EpigraphConvexStep : Prop :=
  Convex ℝ {q : Plane × ℝ | legendreH q.1 ≤ (q.2 : EReal)}

/-- **Step of Lemma 6.1** (first case): if `c, d ≤ 0` and
`|cd| ≥ 1/4`, then `h*(c, d) = 0` (`legendreTransform`, eq. `eq:legendre-rep`). -/
def Lemma61TransformZeroStep : Prop :=
  ∀ ξ : Plane, ξ 0 ≤ 0 → ξ 1 ≤ 0 → 1 / 4 ≤ |ξ 0 * ξ 1| → legendreTransform legendreH ξ = 0

/-- **Step of Lemma 6.1** (second case): if not
(`c, d ≤ 0` and `|cd| ≥ 1/4`), then `h*(c, d) = +∞`. -/
def Lemma61TransformTopStep : Prop :=
  ∀ ξ : Plane, ¬ (ξ 0 ≤ 0 ∧ ξ 1 ≤ 0 ∧ 1 / 4 ≤ |ξ 0 * ξ 1|) → legendreTransform legendreH ξ = ⊤

/-- **Lemma 6.1** from its steps. -/
theorem lemma61_of_steps (hC : Lemma61EpigraphConvexStep) (hZ : Lemma61TransformZeroStep)
    (hT : Lemma61TransformTopStep) : Lemma61LegendreConvexStmt := by
  refine ⟨hC, fun ξ => ?_⟩
  split_ifs with h
  · exact hZ ξ h.1 h.2.1 h.2.2
  · exact hT ξ h

end ParetoPeeling
