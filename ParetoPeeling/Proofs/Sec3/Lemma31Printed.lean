import ParetoPeeling.Steps.Sec3.Lemma31

/-! # Lemma 3.1 as printed

`lemma31`: Lemma 3.1 (`lemma:nds-change-of-variables`), **as printed**
(`Lemma31NDSChangeOfVariablesStmt`: finite `A`, image intensity `|v × w| g(z)`), unconditional.

The first equality `ℓ^Q(X_g ∩ A) = ℓ(L_Q(X_g ∩ A))` is deterministic (`qLongestChain_eq_longestChain_image`, as in
`lemma31Corrected_of_steps`). For the equality in law: a finite set is Lebesgue-null, so it has
mean measure `0` for a Poisson process of any intensity `h(x) dx`, which a.s. misses it
(`IsPoissonPointProcess.ae_inter_eq_empty_of_finite`); hence both `ℓ(L_Q(X_g ∩ A))` and `ℓ(X_{g'} ∩ L_Q(A))` are a.s.
`ℓ(∅) = 0`, and both laws are the Dirac mass at `0`. The printed statement is therefore true, for any intensity `g'`
of the second process; the form used by its consumers (`A` a rhombus) is
`lemma31Corrected` (`ParetoPeeling.Proofs.Sec3.NDSConsistency`).
-/

open MeasureTheory ProbabilityTheory

namespace ParetoPeeling

universe u u'

/-- A Poisson point process of intensity `h(x) dx` on `ℝ²` a.s. has no point in a fixed finite set `A`: the set `A`
is Lebesgue-null, so its mean measure `∫_A h⁺` is `0` (the void probability `exp(-0) = 1`). -/
lemma IsPoissonPointProcess.ae_inter_eq_empty_of_finite {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → Set Plane} {h : Plane → ℝ} (hX : IsPoissonPointProcess P X (poissonIntensity Set.univ h))
    {A : Set Plane} (hA : A.Finite) : ∀ᵐ ω ∂P, X ω ∩ A = ∅ := by
  refine hX.ae_inter_eq_empty_of_measure_eq_zero hA.measurableSet ?_
  rw [poissonIntensity_apply _ _ hA.measurableSet, Set.inter_univ]
  exact setLIntegral_measure_zero _ _ (hA.measure_zero _)

/-- **Lemma 3.1** (`lemma:nds-change-of-variables`; statement
`Lemma31NDSChangeOfVariablesStmt`), **as printed**, unconditional: for a proper cone `Q` with extremal directions
`w, v`, a Poisson point process `X_g` of continuous intensity `g ≥ 0`, any Poisson point process `X_{g'}` of intensity
`g' = |v × w| g` and every finite `A ⊆ ℝ²`, `ℓ^Q(X_g ∩ A) = ℓ(L_Q(X_g ∩ A))` for every `ω` and
`ℓ(L_Q(X_g ∩ A)) =^𝒟 ℓ(X_{g'} ∩ L_Q(A))`. Both sides of the equality in law are a.s. `0`. -/
theorem lemma31 : Lemma31NDSChangeOfVariablesStmt.{u, u'} := by
  intro Q w v hQ hwv g _ _ Ω _ P _ X hX Ω' _ P' _ Y hY A hA
  have hc : cross w v ≠ 0 := cross_ne_zero_of_isExtremalPair hQ hwv
  refine ⟨fun ω => qLongestChain_eq_longestChain_image hwv hc _, ?_⟩
  have hX0 : (fun ω => longestChain (qLinearMap w v '' (X ω ∩ A))) =ᵐ[P] fun _ => (0 : ℕ∞) := by
    filter_upwards [hX.ae_inter_eq_empty_of_finite hA] with ω hω
    rw [hω, Set.image_empty, longestChain_empty]
  have hY0 : (fun ω' => longestChain (Y ω' ∩ qLinearMap w v '' A)) =ᵐ[P'] fun _ => (0 : ℕ∞) := by
    filter_upwards [hY.ae_inter_eq_empty_of_finite (hA.image _)] with ω' hω'
    rw [hω', longestChain_empty]
  refine ⟨aemeasurable_const.congr hX0.symm, aemeasurable_const.congr hY0.symm, ?_⟩
  rw [Measure.map_congr hX0, Measure.map_congr hY0, Measure.map_const, Measure.map_const, measure_univ,
    measure_univ]

end ParetoPeeling
