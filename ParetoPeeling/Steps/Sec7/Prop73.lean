import ParetoPeeling.Statements.Section2
import ParetoPeeling.Statements.Section7
import ParetoPeeling.Statements.Section7Cones
import ParetoPeeling.Steps.Sec7.Prop74

/-! # Steps of the proof of Proposition 7.3 (`prop:special-pareto`)

Division into steps of the printed proof of Proposition 7.3 (Section 7.8),
which combines Propositions 7.4-7.6, Lemmas 7.8-7.9 and Corollary 2.1.

The printed proof takes `ζ(q)`, `R̄₁(q)` from Proposition 7.5 and `R̄₂(q)` from Lemma 7.8, and sets
`R̄(q) = min(R̄₁(q), R̄₂(q))`. The statement uses closed balls `B(q, R̄(q))` (`Metric.closedBall`) while
Proposition 7.5 and Lemma 7.8 use open balls (`Metric.ball`, see `ParetoPeeling.Statements.Section7`, "Balls"): the formal
proof takes `R̄(q) = min(R̄₁(q), R̄₂(q)) / 2`, so that `B(q, R̄(q))` lies in both open balls.

By Corollary 2.1 (applied to the finite, hence compact, set `S = {x^{+,+}, x^{-,+}, x^{+,-}, x^{-,-}}`), it suffices
to prove `S ∩ int(Q_p) ≠ ∅` for every `p ∈ 𝒩*` (eq. `E: cone inclusion`) and `0 ∈ int(conv(S))`
(eq. `E: convex part`, Lemma 7.9 for `q'`). For `p ∈ 𝒩*` the proof distinguishes:

* Case 1 (`p ∈ N(q')` or `-p ∈ N(q')`): for `p' ∈ N(q')`, Propositions 7.5-7.6 and Lemma 7.8 give
  `A_ζ(q) ∩ Q_{+,+}(q') ⊆ Q_{p'}` and `A_ζ(q) ∩ Q_{-,+}(q') ⊆ -Q_{p'}`; since `A_ζ(q)` is open
  (`isOpen_conicNbhd`), `x^{+,+} ∈ int(Q_{p'})` and `x^{-,+} ∈ int(-Q_{p'})`. For `-p ∈ N(q')`, use
  `-Q_{-p} = Q_p` (eq. `eq:negation-thing`, `PlanarNorm.flatCone_neg`).
* Case 2 (`{p, -p} ∩ N(q') = ∅`): Proposition 7.4 (for `q' ∈ ℰ̃`) puts `𝒬_p` in one quadrant
  `Q_•(q')`, and `Prop73RotatedQuadrantStep` gives the quadrant following `•` clockwise inside `Q_p`.

Steps:
* `Prop73ExtremeUnitStep`: `ℰ ⊆ {φ = 1}` (used tacitly, `q' ∈ B(q, R̄(q)) ∩ {φ = 1}` for
  `q' ∈ ℰ̃`, and for `q ∈ ℰ̃` in Proposition 7.6, which assumes `q ∈ {φ = 1}`);
* `Prop73RotatedQuadrantStep` (eqs. `eq:planar_thing`, `eq:coordinates`): if `𝒬_p ⊆ Q_•(q')`,
  then `Q_{•'}(q') ⊆ Q_p`, where `(+,+)' = (+,-)`, `(-,+)' = (+,+)`, `(+,-)' = (-,-)`, `(-,-)' = (-,+)`. The paper
  writes the first two and reduces the others to them through `𝒬_{-p} = -𝒬_p`, `Q_{-p} = -Q_p`; the
  step states all four directly.
-/

open scoped InnerProductSpace Pointwise

namespace ParetoPeeling

/-- The double cone `A_ε(v)` is open (it is defined by a strict
inequality between continuous functions). -/
lemma isOpen_conicNbhd (ε : ℝ) (v : Plane) : IsOpen (conicNbhd ε v) :=
  isOpen_lt (continuous_abs.comp (continuous_id.inner continuous_const))
    (continuous_const.mul (continuous_abs.comp (continuous_id.inner continuous_const)))

/-- **Step of Proposition 7.3** (used tacitly): every extreme point of
the unit ball `{φ ≤ 1}` lies on the unit sphere `{φ = 1}`, so `ℰ̃ ⊆ ℰ ⊆ {φ = 1}`. -/
def Prop73ExtremeUnitStep : Prop :=
  ∀ φ : PlanarNorm, ∀ q ∈ φ.extremeSet, φ q = 1

/-- **Step of Proposition 7.3** (eqs. `eq:planar_thing` and `eq:coordinates`):
for `p ∈ 𝒩*` and `q' ≠ 0`, if `𝒬_p` lies in a quadrant `Q_•(q')`, then the quadrant following
`•` clockwise lies in `Q_p`: `𝒬_p ⊆ Q_{+,+}(q') ⟹ Q_{+,-}(q') ⊆ Q_p`, `𝒬_p ⊆ Q_{-,+}(q') ⟹ Q_{+,+}(q') ⊆ Q_p`,
`𝒬_p ⊆ Q_{+,-}(q') ⟹ Q_{-,-}(q') ⊆ Q_p` and `𝒬_p ⊆ Q_{-,-}(q') ⟹ Q_{-,+}(q') ⊆ Q_p`. -/
def Prop73RotatedQuadrantStep : Prop :=
  ∀ φ : PlanarNorm, ∀ p ∈ φ.cornerSet, ∀ q' : Plane, q' ≠ 0 →
    (φ.facetCone p ⊆ quadrantPlusPlus q' → quadrantPlusMinus q' ⊆ φ.flatCone p) ∧
    (φ.facetCone p ⊆ quadrantMinusPlus q' → quadrantPlusPlus q' ⊆ φ.flatCone p) ∧
    (φ.facetCone p ⊆ quadrantPlusMinus q' → quadrantMinusMinus q' ⊆ φ.flatCone p) ∧
    (φ.facetCone p ⊆ quadrantMinusMinus q' → quadrantMinusPlus q' ⊆ φ.flatCone p)

/-- **Proposition 7.3** from Corollary 2.1, Propositions 7.4-7.6, Lemmas 7.8-7.9 and the two steps,
with `ζ(q)` from Proposition 7.5 and
`R̄(q) = min(R̄₁(q), R̄₂(q)) / 2`. -/
theorem prop73_of_steps (hcor : Cor21Stmt) (h74 : Prop74BasicGeneralityStmt) (h75 : Prop75EpsilonChoiceStmt)
    (h76 : Prop76ConvexityStmt) (h78 : Lemma78LimitingDirectionStmt) (h79 : Lemma79ConvexThingStmt)
    (hU : Prop73ExtremeUnitStep) (hR : Prop73RotatedQuadrantStep) : Prop73SpecialParetoStmt := by
  intro φ
  choose! R₁ hR₁ ζ hζ hε using h75 φ
  have h78φ : ∀ q ∈ φ.offFacetExtremeSet, ∃ R₂ : ℝ, 0 < R₂ ∧
      ∀ q' ∈ Metric.ball q R₂ ∩ {x | φ x = 1},
        quadrantPlusPlus q' ∩ conicNbhd (ζ q) q ⊆ {v | 0 ≤ ⟪v, q⟫_ℝ} ∧
          quadrantMinusPlus q' ∩ conicNbhd (ζ q) q ⊆ {v | ⟪v, q⟫_ℝ ≤ 0} :=
    fun q hq => h78 φ q hq (ζ q) (hζ q hq) ⟨R₁ q, hR₁ q hq, hε q hq⟩
  choose! R₂ hR₂ hL using h78φ
  refine ⟨ζ, fun q => min (R₁ q) (R₂ q) / 2,
    fun q hq => ⟨hζ q hq, half_pos (lt_min (hR₁ q hq) (hR₂ q hq))⟩, ?_⟩
  intro q hq q' ⟨hq'B, hq'E⟩ xPP xMP xPM xMM hPP hMP hPM hMM
  have hq1 : φ q = 1 := hU φ q hq.1
  have hq'1 : φ q' = 1 := hU φ q' hq'E.1
  have hq'0 : q' ≠ 0 := PlanarNorm.ne_zero_of_mem_offFacetExtremeSet (φ := φ) hq'E
  have hdist : dist q' q < min (R₁ q) (R₂ q) :=
    (Metric.mem_closedBall.mp hq'B).trans_lt (half_lt_self (lt_min (hR₁ q hq) (hR₂ q hq)))
  have hB₁ : q' ∈ Metric.ball q (R₁ q) ∩ {x | φ x = 1} :=
    ⟨Metric.mem_ball.mpr (hdist.trans_le (min_le_left _ _)), hq'1⟩
  have hB₂ : q' ∈ Metric.ball q (R₂ q) ∩ {x | φ x = 1} :=
    ⟨Metric.mem_ball.mpr (hdist.trans_le (min_le_right _ _)), hq'1⟩
  -- Case 1 for a corner `p' ∈ N(q')`.
  have hcase1 : ∀ p' ∈ φ.perpCorners q',
      xPP ∈ interior (φ.flatCone p') ∧ xMP ∈ interior (-φ.flatCone p') := by
    intro p' hp'
    obtain ⟨hup, hcap⟩ := hε q hq q' hB₁ p' hp'
    obtain ⟨h76a, h76b⟩ := h76 φ q hq1 p' hp'.1 (ζ q) (hζ q hq) hup hcap
    obtain ⟨hLa, hLb⟩ := hL q hq q' hB₂
    have hA := isOpen_conicNbhd (ζ q) q
    refine ⟨interior_maximal ?_ (hA.inter isOpen_interior) hPP,
      interior_maximal ?_ (hA.inter isOpen_interior) hMP⟩
    · rintro v ⟨hvA, hvQ⟩
      exact h76a ⟨hvA, hLa ⟨interior_subset hvQ, hvA⟩⟩
    · rintro v ⟨hvA, hvQ⟩
      exact h76b ⟨hvA, hLb ⟨interior_subset hvQ, hvA⟩⟩
  have hS : IsCompact ({xPP, xMP, xPM, xMM} : Set Plane) := (Set.toFinite _).isCompact
  rw [hcor φ _ hS 0]
  refine ⟨fun p hp => ?_, h79 q' hq'0 xPP xMP xPM xMM hPP.2 hMP.2 hPM hMM⟩
  rw [zero_vadd]
  have hmem : ∀ x ∈ ({xPP, xMP, xPM, xMM} : Set Plane), x ∈ interior (φ.flatCone p) →
      ({xPP, xMP, xPM, xMM} : Set Plane) ∩ interior (φ.flatCone p) ≠ ∅ :=
    fun x hx h => Set.nonempty_iff_ne_empty.mp ⟨x, hx, h⟩
  by_cases h₁ : p ∈ φ.perpCorners q'
  · exact hmem xPP (by simp) (hcase1 p h₁).1
  by_cases h₂ : -p ∈ φ.perpCorners q'
  · have h := (hcase1 (-p) h₂).2
    rw [PlanarNorm.flatCone_neg (φ := φ), neg_neg] at h
    exact hmem xMP (by simp) h
  -- Case 2.
  have hempty : ({p, -p} : Set Plane) ∩ φ.perpCorners q' = ∅ := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false,
      iff_false, not_and]
    rintro (rfl | rfl) <;> assumption
  obtain ⟨hr₁, hr₂, hr₃, hr₄⟩ := hR φ p hp q' hq'0
  rcases (h74 φ).2 q' hq'E p hp hempty with h | h | h | h
  · exact hmem xPM (by simp) (interior_mono (hr₁ h) hPM)
  · exact hmem xPP (by simp) (interior_mono (hr₂ h) hPP.2)
  · exact hmem xMM (by simp) (interior_mono (hr₃ h) hMM)
  · exact hmem xMP (by simp) (interior_mono (hr₄ h) hMP.2)

end ParetoPeeling
