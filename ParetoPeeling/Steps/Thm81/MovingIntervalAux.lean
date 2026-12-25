import ParetoPeeling.Statements.Thm81Replacement

/-! # Named auxiliary inputs for the moving-interval chain bounds (statements only)

These are elementary facts about cone intervals, rational points and the shape `g`, stated as
named Props so that they can be proved separately and used as hypotheses. The sup-norm
`linfNorm` is used throughout, as in `ChainShapeEnclosure.lean`.

* `Thm81ConeIntervalUpperSemicont` (L4): the cone interval `[0, r]_K` is upper semicontinuous in
  its endpoint `r`.
* `Thm81RationalDenseLinf` (L5a): rational points are dense for the sup-norm.
* `Thm81ShapeContinuousLinf` (L5b): the shape `g` is continuous at interior points of the cone,
  for the sup-norm. -/

open Set Filter Topology

namespace ParetoPeeling.HigherDim

/-- The point of `Space d` with rational coordinates `r j`. -/
noncomputable def ratPoint {d : ℕ} (r : Fin d → ℚ) : Space d :=
  WithLp.toLp 2 (fun j => (r j : ℝ))

/-- **L4 (upper semicontinuity of cone intervals in the endpoint).** For every signed cone, every
`q` and every `δ > 0`, there is `η > 0` such that `linfNorm (r - q) < η` implies that every point
of the cone interval `[0, r]_K` lies within sup-norm distance `δ` of a point of `[0, q]_K`. -/
def Thm81ConeIntervalUpperSemicont : Prop :=
  ∀ (d : ℕ) (k : Fin d) (s : Bool) (q : Space d) (δ : ℝ), 0 < δ →
    ∃ η : ℝ, 0 < η ∧ ∀ r : Space d, linfNorm (r - q) < η →
      ∀ z ∈ coneInterval (linfCone k s) r, ∃ w ∈ coneInterval (linfCone k s) q,
        linfNorm (z - w) < δ

/-- **L5a (rational density).** Every point of `Space d` is approximated in sup-norm, within any
`δ > 0`, by a point with rational coordinates. -/
def Thm81RationalDenseLinf : Prop :=
  ∀ (d : ℕ) (v : Space d) (δ : ℝ), 0 < δ →
    ∃ r : Fin d → ℚ, linfNorm (ratPoint r - v) < δ

/-- **L5b (continuity of the shape at interior points).** If `g` is continuous on a signed cone
and `q` is an interior point of that cone, then for every `ε > 0` there is `δ > 0` such that
`linfNorm (w - q) < δ` implies `|g w - g q| < ε`. -/
def Thm81ShapeContinuousLinf : Prop :=
  ∀ (d : ℕ) (k : Fin d) (s : Bool) (g : Space d → ℝ) (q : Space d),
    ContinuousOn g (linfCone k s) → q ∈ interior (linfCone k s) →
      ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
        ∀ w : Space d, linfNorm (w - q) < δ → |g w - g q| < ε

end ParetoPeeling.HigherDim
