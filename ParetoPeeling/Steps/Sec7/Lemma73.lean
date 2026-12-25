import ParetoPeeling.Statements.Section2
import ParetoPeeling.Statements.Section7
import ParetoPeeling.Steps.Sec7.Lemma74
import ParetoPeeling.Steps.Sec4.Lemma42
import ParetoPeeling.Infra.HalfRelaxed
import ParetoPeeling.Infra.ParetoHull

/-! # Reduction of Lemma 7.3 (`lemma:degenerate-directions-nonzero`) to its steps

Lemma 7.3 (proof sketched): on an event of
probability 1, a smooth `ψ` touching `u_*` from below at `x₀ ∈ U` has `Dψ(x₀) ≠ 0`.

The proof argues by contradiction. "By an affine transformation, using Corollary 2.3, we may assume
`Q_p = [0, ∞)²`": this is `lemma73_of_steps`, which transports the whole statement by a linear
bijection `T` (the image process `T(X_{nf})` is a Poisson process of intensity `n c f ∘ T^{-1}` on `T(U)`, the
heights are preserved by Corollary 2.3 for the norm `φ ∘ T^{-1}`, and so are `u_*`, the contact and the
vanishing of the gradient). The printed proof has the wrong orientation here: with `Q_p = [0, ∞)²` the facet cone is
`𝒬_p = (-∞, 0] × [0, ∞)`, as in the proof of Lemma 7.1.

Steps:
* `Lemma73NormalFormStep`: for `p ∈ 𝒩*` there is a linear bijection `T` and a corner `p'` of `φ ∘ T^{-1}` whose
  flat cone is `[0, ∞)²`;
* `Lemma73IntensityStep`: the change of variables for the intensity (implicit);
* `Lemma73QuadrantStep`: Lemma 7.3 when some `Q_p = [0, ∞)²`.

**Gap G-ρ (Lemma 7.3).** Lemma 7.4 (`Lemma74BoxGrowthStmt`) holds only at rational centres `x₀ ∈ ℚ²`, while the
contact point is arbitrary; the passage from rational centres to a ball around the contact point is
skipped. Made explicit, it applies Lemma 7.4 at rational centres `q → x₀` and needs the gains
`ρ(f(q))` to stay bounded below; the printed Lemma 7.4 gives an arbitrary positive `ρ`, for which they need not
(`ρ` is chosen before `f`, but nothing prevents `ρ(f(q))` from tending to `0` along the rationals). The proof of
Lemma 7.4 gives the monotone function `ρ(t) = 1/(8 √(24/t))`, and a monotone `ρ` suffices:
`ρ(f(q)) ≥ ρ(f(x₀)/2)`. `Lemma74MonotoneStmt` records this strengthened form; it is proved from the steps of
Lemma 7.4 in `ParetoPeeling.Proofs.Sec7.Nonzero`.

Deterministic transport lemmas (proved here): `lowerHalfRelaxedLimit_comp_eq` (`u_*` under a linear change of
variables), `TouchesFromBelowEReal.comp_symm`, `IsSmoothTestFunctionAt.comp_symm`, `gradient_comp_symm_eq_zero`.
-/

open MeasureTheory ProbabilityTheory Filter Set
open scoped InnerProductSpace Pointwise ENNReal

universe u

namespace ParetoPeeling

/-! ## Statements -/

/-- **Lemma 7.4 with a monotone `ρ`** (not printed; it strengthens `Lemma74BoxGrowthStmt` by
`MonotoneOn ρ (0, ∞)`). The proof of Lemma 7.3 applies Lemma 7.4
at rational centres `q` approaching the contact point and needs `ρ(f(q))` bounded below (gap G-ρ, module
docstring). The proof of Lemma 7.4 gives the monotone `ρ(t) = 1/(8 √(24/t))`. -/
def Lemma74MonotoneStmt : Prop :=
  ∀ (φ : PlanarNorm), ∀ p ∈ φ.cornerSet, φ.flatCone p = upperRightQuadrant →
    ∃ ρ : ℝ → ℝ, (∀ t : ℝ, 0 < t → 0 < ρ t) ∧ MonotoneOn ρ (Set.Ioi 0) ∧
      ∀ (U : Set Plane) (f : Plane → ℝ), IsOpen U → Bornology.IsBounded U → IsAdmissibleDensity U f →
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (X : ℕ → Ω → Set Plane),
        (∀ n : ℕ, IsPoissonPointProcess P (X n) (poissonIntensity U fun x => (n : ℝ) * f x)) →
        ∀ᵐ ω ∂P, ∀ x₀ ∈ rationalPoints, ∀ a : ℚ, 0 < a →
          x₀ +ᵥ rect (pt (-a) (-a)) (pt a a) ⊆ {x | x ∈ U ∧ f x₀ / 2 < f x} →
          ∀ yPP yPM yMP yMM : Plane,
            yPP ∈ (x₀ + pt a a) +ᵥ interior (φ.flatCone p) →
            yPM ∈ (x₀ + pt a (-a)) +ᵥ -interior (φ.facetCone p) →
            yMP ∈ (x₀ + pt (-a) a) +ᵥ interior (φ.facetCone p) →
            yMM ∈ (x₀ + pt (-a) (-a)) +ᵥ -interior (φ.flatCone p) →
            ∀ᶠ n : ℕ in atTop,
              min (min (heightReal φ (X n ω) yPP) (heightReal φ (X n ω) yPM))
                  (min (heightReal φ (X n ω) yMP) (heightReal φ (X n ω) yMM)) +
                  ρ (f x₀) * a * Real.sqrt n ≤
                heightReal φ (X n ω) x₀

/-- The monotone form gives the printed Lemma 7.4. -/
theorem lemma74_of_monotone (h : Lemma74MonotoneStmt.{u}) : Lemma74BoxGrowthStmt.{u} := by
  intro φ p hp hQ
  obtain ⟨ρ, hρ, -, h'⟩ := h φ p hp hQ
  exact ⟨ρ, hρ, h'⟩

/-- **Step of Lemma 7.3** ("by an affine transformation ... we may assume `Q_p = [0, ∞)²`"): for
`p ∈ 𝒩*` there are a linear bijection `T` of `ℝ²` and a corner `p'` of the norm `φ ∘ T^{-1}` (the norm of the
corrected Corollary 2.3, `Cor23AffineStmt`) with `Q_{p'} = [0, ∞)²`. -/
def Lemma73NormalFormStep : Prop :=
  ∀ (φ : PlanarNorm), ∀ p ∈ φ.cornerSet, ∃ T : Plane ≃L[ℝ] Plane,
    ∃ p' ∈ (φ.compLinearEquiv T.toLinearEquiv.symm).cornerSet,
      (φ.compLinearEquiv T.toLinearEquiv.symm).flatCone p' = upperRightQuadrant

/-- **Step of Lemma 7.3** (change of variables, implicit): for a linear bijection `T` there is
`c > 0` (namely `|det T|⁻¹`) such that, for `U` open, the image under `T` of the intensity `n f(x) 1_U(x) dx` is
`n c f(T^{-1} z) 1_{T(U)}(z) dz`. -/
def Lemma73IntensityStep : Prop :=
  ∀ T : Plane ≃L[ℝ] Plane, ∃ c : ℝ, 0 < c ∧ ∀ (U : Set Plane) (f : Plane → ℝ), IsOpen U → ∀ n : ℕ,
    (poissonIntensity U fun x => (n : ℝ) * f x).map T =
      poissonIntensity (T '' U) fun z => (n : ℝ) * (c * f (T.symm z))

/-- **Step of Lemma 7.3**: Lemma 7.3 (`Lemma73NonzeroStmt`) for a norm `φ` with a corner `p`
such that `Q_p = [0, ∞)²`. -/
def Lemma73QuadrantStep : Prop :=
  ∀ (φ : PlanarNorm), ∀ p ∈ φ.cornerSet, φ.flatCone p = upperRightQuadrant →
    ∀ (U : Set Plane) (f : Plane → ℝ), IsOpen U → Bornology.IsBounded U → IsAdmissibleDensity U f →
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (X : ℕ → Ω → Set Plane),
      (∀ n : ℕ, IsPoissonPointProcess P (X n) (poissonIntensity U fun x => (n : ℝ) * f x)) →
      ∀ᵐ ω ∂P, ∀ x₀ ∈ U, ∀ ψ : Plane → ℝ, IsSmoothTestFunctionAt ψ x₀ →
        TouchesFromBelowEReal ψ (lowerHalfRelaxedLimit fun n => rescaledHeight φ n (X n ω)) x₀ →
          gradient ψ x₀ ≠ 0

/-! ## Transport by a linear change of variables -/

/-- Composing with a continuous linear map `T` can only increase the lower half-relaxed limit
(eq. `eq:lower-half-relaxed`): `u_*(T x) ≤ (u ∘ T)_*(x)`, since `‖y - x‖ + n⁻¹ ≤ δ / (‖T‖ + 1)` forces
`‖T y - T x‖ + n⁻¹ ≤ δ`. -/
lemma lowerHalfRelaxedLimit_le_comp (T : Plane →L[ℝ] Plane) (u : ℕ → Plane → ℝ) (x : Plane) :
    lowerHalfRelaxedLimit u (T x) ≤ lowerHalfRelaxedLimit (fun n y => u n (T y)) x := by
  rw [lowerHalfRelaxedLimit_eq_iSup_relaxedInf]
  refine iSup₂_le fun δ hδ => ?_
  have hK : 0 < ‖T‖ + 1 := by positivity
  refine le_trans ?_ (relaxedInf_le_lowerHalfRelaxedLimit (u := fun n y => u n (T y)) (div_pos hδ hK))
  refine le_iInf₂ fun n hn => le_iInf₂ fun y hy => ?_
  have h1 : ‖T y - T x‖ ≤ ‖T‖ * ‖y - x‖ := by rw [← map_sub]; exact T.le_opNorm _
  have hn' : 0 ≤ (n : ℝ)⁻¹ := by positivity
  have h2 : (‖y - x‖ + (n : ℝ)⁻¹) * (‖T‖ + 1) ≤ δ := (le_div_iff₀ hK).1 hy
  exact relaxedInf_le_coe (u := u) hn (by
    nlinarith [norm_nonneg (y - x), norm_nonneg T, mul_nonneg (norm_nonneg T) hn'])

/-- `u_*` commutes with a linear change of variables: if `u_n(y) = u'_n(T y)` for all `n, y`, then
`u'_*(T x) = u_*(x)`. -/
lemma lowerHalfRelaxedLimit_comp_eq (T : Plane ≃L[ℝ] Plane) {u u' : ℕ → Plane → ℝ}
    (h : ∀ n y, u n y = u' n (T y)) (x : Plane) :
    lowerHalfRelaxedLimit u' (T x) = lowerHalfRelaxedLimit u x := by
  apply le_antisymm
  · have := lowerHalfRelaxedLimit_le_comp (T : Plane →L[ℝ] Plane) u' x
    simp only [ContinuousLinearEquiv.coe_coe, ← h] at this
    exact this
  · have := lowerHalfRelaxedLimit_le_comp (T.symm : Plane →L[ℝ] Plane) u (T x)
    have he : ∀ n y, u n (T.symm y) = u' n y := fun n y => by rw [h, T.apply_symm_apply]
    simp only [ContinuousLinearEquiv.coe_coe, he, T.symm_apply_apply] at this
    exact this

/-- Touching from below is preserved by a linear change of variables: if `ψ` touches `v` from below at `x₀` and
`v'(T x) = v(x)`, then `ψ ∘ T^{-1}` touches `v'` from below at `T x₀`. -/
lemma TouchesFromBelowEReal.comp_symm (T : Plane ≃L[ℝ] Plane) {ψ : Plane → ℝ} {v v' : Plane → EReal}
    {x₀ : Plane} (hv : ∀ x, v' (T x) = v x) (h : TouchesFromBelowEReal ψ v x₀) :
    TouchesFromBelowEReal (ψ ∘ T.symm) v' (T x₀) := by
  obtain ⟨r, hr, hle, heq⟩ := h
  have hK : 0 < ‖(T.symm : Plane →L[ℝ] Plane)‖ + 1 := by positivity
  refine ⟨r / (‖(T.symm : Plane →L[ℝ] Plane)‖ + 1), div_pos hr hK, fun y hy => ?_, ?_⟩
  · have hy' : T.symm y ∈ Metric.closedBall x₀ r := by
      rw [Metric.mem_closedBall, dist_eq_norm] at hy ⊢
      have h1 : ‖T.symm y - x₀‖ ≤ ‖(T.symm : Plane →L[ℝ] Plane)‖ * ‖y - T x₀‖ := by
        have : T.symm y - x₀ = (T.symm : Plane →L[ℝ] Plane) (y - T x₀) := by simp
        rw [this]
        exact ContinuousLinearMap.le_opNorm _ _
      have h2 : ‖y - T x₀‖ * (‖(T.symm : Plane →L[ℝ] Plane)‖ + 1) ≤ r := (le_div_iff₀ hK).1 hy
      nlinarith [norm_nonneg (y - T x₀), norm_nonneg (T.symm : Plane →L[ℝ] Plane)]
    have := hle _ hy'
    rw [← hv, T.apply_symm_apply] at this
    exact this
  · simp only [Function.comp_apply, T.symm_apply_apply, hv]
    exact heq

/-- A smooth test function at `x₀` composed with `T^{-1}` is a smooth test function at `T x₀`. -/
lemma IsSmoothTestFunctionAt.comp_symm (T : Plane ≃L[ℝ] Plane) {ψ : Plane → ℝ} {x₀ : Plane}
    (h : IsSmoothTestFunctionAt ψ x₀) : IsSmoothTestFunctionAt (ψ ∘ T.symm) (T x₀) := by
  obtain ⟨V, hV, hψ⟩ := h
  refine ⟨T.symm ⁻¹' V, T.symm.continuous.continuousAt.preimage_mem_nhds (by rwa [T.symm_apply_apply]), ?_⟩
  have := hψ.comp_continuousLinearMap (T.symm : Plane →L[ℝ] Plane)
  simpa only [ContinuousLinearEquiv.coe_coe] using this

/-- If `Dψ(x₀) = 0` then `D(ψ ∘ T^{-1})(T x₀) = 0`. -/
lemma gradient_comp_symm_eq_zero (T : Plane ≃L[ℝ] Plane) {ψ : Plane → ℝ} {x₀ : Plane}
    (h : gradient ψ x₀ = 0) : gradient (ψ ∘ T.symm) (T x₀) = 0 := by
  have hf : fderiv ℝ ψ x₀ = 0 := by simpa [gradient] using h
  simp only [gradient, T.symm.comp_right_fderiv, T.symm_apply_apply, hf, ContinuousLinearMap.zero_comp,
    map_zero]

/-! ## The reduction -/

/-- **Lemma 7.3 from its steps**. Fix `p ∈ 𝒩*` (nonempty by
eq. `eq:linear-assumption`, `PlanarNorm.hasBoundaryFacet_iff_cornerSet_nonempty`) and `T`, `p'` from
`Lemma73NormalFormStep`. On the event where every `X_{nf}` is finite (so that Corollary 2.3 applies) and where
`Lemma73QuadrantStep` holds for `φ ∘ T^{-1}`, `T(U)`, `c f ∘ T^{-1}` and the image processes `T(X_{nf})`, the
rescaled heights satisfy `ū_n(y) = ū'_n(T y)`, hence `u'_*(T x) = u_*(x)`; a test function `ψ` touching `u_*` at
`x₀` with `Dψ(x₀) = 0` would give `ψ ∘ T^{-1}` touching `u'_*` at `T x₀` with zero gradient. -/
theorem lemma73_of_steps (h23 : Cor23AffineStmt) (hnf : Lemma73NormalFormStep) (hint : Lemma73IntensityStep)
    (hquad : Lemma73QuadrantStep.{u}) : Lemma73NonzeroStmt.{u} := by
  intro φ U f hφ hU hUb hf Ω _ P _ X hX
  obtain ⟨p, hp⟩ := φ.hasBoundaryFacet_iff_cornerSet_nonempty.1 hφ
  obtain ⟨T, p', hp', hQ'⟩ := hnf φ p hp
  obtain ⟨c, hc, hmap⟩ := hint T
  have hU' : IsOpen (T '' U) := T.isOpenMap U hU
  have hUb' : Bornology.IsBounded (T '' U) := T.lipschitz.isBounded_image hUb
  have hmem : ∀ z ∈ T '' U, T.symm z ∈ U := by
    rintro _ ⟨x, hx, rfl⟩
    simpa using hx
  have hf' : IsAdmissibleDensity (T '' U) fun z => c * f (T.symm z) := by
    obtain ⟨⟨C, hC⟩, hpos, hcont⟩ := hf
    refine ⟨⟨c * C, fun z hz => mul_le_mul_of_nonneg_left (hC _ (hmem z hz)) hc.le⟩,
      fun z hz => mul_pos hc (hpos _ (hmem z hz)), ?_⟩
    exact continuousOn_const.mul (hcont.comp T.symm.continuous.continuousOn hmem)
  have hX' : ∀ n : ℕ, IsPoissonPointProcess P (fun ω => T '' X n ω)
      (poissonIntensity (T '' U) fun z => (n : ℝ) * (c * f (T.symm z))) := fun n => by
    rw [← hmap U f hU n]
    exact (hX n).image T.continuous.measurable T.injective
  have hfin : ∀ᵐ ω ∂P, ∀ n, (X n ω).Finite := by
    refine ae_all_iff.2 fun n => ?_
    have := (hX n).ae_finite_inter MeasurableSet.univ (hf.poissonIntensity_lt_top hUb n _)
    simpa using this
  filter_upwards [hfin, hquad _ p' hp' hQ' _ _ hU' hUb' hf' Ω P (fun n ω => T '' X n ω) hX']
    with ω hfinω hω
  intro x₀ hx₀ ψ hψ htouch hgrad
  have hu : ∀ n y, rescaledHeight φ n (X n ω) y =
      rescaledHeight (φ.compLinearEquiv T.toLinearEquiv.symm) n (T '' X n ω) (T y) := fun n y => by
    simp only [rescaledHeight, heightReal, h23 φ (X n ω) (hfinω n) T.toLinearEquiv y,
      ContinuousLinearEquiv.coe_toLinearEquiv]
  have hlim := lowerHalfRelaxedLimit_comp_eq T (u := fun n => rescaledHeight φ n (X n ω))
    (u' := fun n => rescaledHeight (φ.compLinearEquiv T.toLinearEquiv.symm) n (T '' X n ω)) hu
  exact hω (T x₀) (mem_image_of_mem _ hx₀) (ψ ∘ T.symm) (hψ.comp_symm T) (htouch.comp_symm T hlim)
    (gradient_comp_symm_eq_zero T hgrad)

end ParetoPeeling
