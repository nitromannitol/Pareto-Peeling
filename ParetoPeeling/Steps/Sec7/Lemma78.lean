import ParetoPeeling.Steps.Sec7.Prop74

/-! # Steps of the proof of Lemma 7.8 (`lemma:limiting-direction-part`)

Division into steps of the printed proof of Lemma 7.8.

The printed proof argues by contradiction with a sequence `q_n → q` and a limit `v_* ∈ Q_{+,+}(q) ∩ Ā_ζ(q)` of
unit vectors `v_n ∈ Q_{+,+}(q_n) ∩ A_ζ(q)` with `⟨v_n, q⟩ ≤ 0`. The formal proof replaces the compactness
argument by the explicit radius `R̄₂(q) = |q| / (1 + ζ)`:

* `Lemma78SignStep`: for `v ∈ A_ζ(q)`, `|v| |q| ≤ |⟨v, q⟩| + |⟨v, q^⊥⟩| < (1 + ζ) |⟨v, q⟩|`, hence
  `|⟨v, q' - q⟩| ≤ |v| |q' - q| < |⟨v, q⟩|` when `|q' - q| < |q| / (1 + ζ)`, and `⟨v, q'⟩` has the sign of
  `⟨v, q⟩`.

As in the printed proof, only `ζ > 0` and `q ≠ 0` are used: the hypothesis that `ζ` comes from
Proposition 7.5 is not needed, and only the first coordinate `⟨v, q'⟩` of the quadrants `Q_{±,+}(q')` matters.
-/

open scoped InnerProductSpace

namespace ParetoPeeling

/-- **Step of Lemma 7.8**: for `q ≠ 0`, `ζ > 0`,
`q' ∈ B(q, |q| / (1 + ζ))` and `v ∈ A_ζ(q)`, the numbers `⟨v, q'⟩` and `⟨v, q⟩` have the same strict sign. -/
def Lemma78SignStep : Prop :=
  ∀ q : Plane, q ≠ 0 → ∀ ζ : ℝ, 0 < ζ → ∀ q' ∈ Metric.ball q (‖q‖ / (1 + ζ)), ∀ v ∈ conicNbhd ζ q,
    (⟪v, q⟫_ℝ < 0 → ⟪v, q'⟫_ℝ < 0) ∧ (0 < ⟪v, q⟫_ℝ → 0 < ⟪v, q'⟫_ℝ)

/-- Lemma 7.8 from its step, with `R̄₂(q) = |q| / (1 + ζ)`. -/
theorem lemma78_of_steps (hS : Lemma78SignStep) : Lemma78LimitingDirectionStmt := by
  intro φ q hq ζ hζ _
  have hq0 := φ.ne_zero_of_mem_offFacetExtremeSet hq
  refine ⟨‖q‖ / (1 + ζ), div_pos (norm_pos_iff.mpr hq0) (by linarith), fun q' hq' => ⟨?_, ?_⟩⟩
  · rintro v ⟨hv1, hv2⟩
    exact not_lt.mp fun h => absurd hv1.1 (not_le.mpr ((hS q hq0 ζ hζ q' hq'.1 v hv2).1 h))
  · rintro v ⟨hv1, hv2⟩
    exact not_lt.mp fun h => absurd hv1.1 (not_le.mpr ((hS q hq0 ζ hζ q' hq'.1 v hv2).2 h))

end ParetoPeeling
