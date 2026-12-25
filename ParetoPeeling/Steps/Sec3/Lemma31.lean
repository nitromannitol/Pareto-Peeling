import ParetoPeeling.Statements.Section3
import ParetoPeeling.Proofs.Sec3.LongestChain
import ParetoPeeling.Proofs.Sec4.LInfEstimate

/-! # Steps of the proof of Lemma 3.1, corrected (`lemma:nds-change-of-variables`)

Lemma 3.1 in the corrected form
`Lemma31NDSChangeOfVariablesCorrectedStmt` (Borel `A`, image intensity `|v × w| g(L_Q^{-1} z)`). The paper's proof
is: `L_Q` is an order isomorphism from `≤_Q` to the component-wise order, and `L_Q(X_g)`
is a Poisson process (mapping theorem). In detail:

* `ℓ^Q(X ∩ A) = ℓ(L_Q(X ∩ A))` for every realization (`qLongestChain_eq_longestChain_image`, from
  `ParetoPeeling.Proofs.Sec4.LInfEstimate`);
* `L_Q(X ∩ A) = L_Q(X) ∩ L_Q(A)` (`L_Q` is injective), and `L_Q(X)` is a Poisson point process of mean measure
  `(L_Q)_*(g(x) dx)` (mapping theorem, `IsPoissonPointProcess.image`);
* `(L_Q)_*(g(x) dx) = |v × w| g(L_Q^{-1} z) dz` (change of variables, `Lemma31ImageIntensityStep`);
* the law of `ℓ(Z ∩ S)` for a Poisson point process `Z` depends only on its mean measure (`Lemma31LawStep`), applied
  to `Z = L_Q(X)` and `Z = Y`, `S = L_Q(A)`.

The proper cone `Q` enters only through `w × v ≠ 0` (`cross_ne_zero_of_isExtremalPair`: a cone with nonempty interior
is not contained in a line).
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace ParetoPeeling

universe u u'

/-- **Step (the law of the longest chain is determined by the mean measure)**: if `Y` and `Y'` are Poisson point
processes (on possibly different probability spaces) with the same mean measure `ν`, finite on bounded boxes, then for
every Borel `S ⊆ ℝ²`, `ℓ(Y ∩ S) =^𝒟 ℓ(Y' ∩ S)`. (Kingman's definition fixes the joint law of the counts of finitely
many sets; `ℓ(Y ∩ S)` is an a.s. limit of functions of such counts.) -/
def Lemma31LawStep : Prop :=
  ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (Y : Ω → Set Plane)
    (Ω' : Type u') [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P'] (Y' : Ω' → Set Plane)
    (ν : Measure Plane), IsPoissonPointProcess P Y ν → IsPoissonPointProcess P' Y' ν →
    (∀ a b : Plane, ν (rect a b) < ⊤) → ∀ S : Set Plane, MeasurableSet S →
      IdentDistrib (fun ω => longestChain (Y ω ∩ S)) (fun ω' => longestChain (Y' ω' ∩ S)) P P'

/-- **Step (change of variables for the intensity)**: for a basis `{w, v}` and a continuous `g ≥ 0`, the image of
`g(x) dx` under `L_Q` (eq. `eq:q-linear-map`) is `|v × w| g(L_Q^{-1} z) dz`, `L_Q^{-1}(a, b) = aw + bv`
(`|det L_Q^{-1}| = |w × v|`). -/
def Lemma31ImageIntensityStep : Prop :=
  ∀ w v : Plane, cross w v ≠ 0 → ∀ g : Plane → ℝ, Continuous g → (∀ x, 0 ≤ g x) →
    (poissonIntensity Set.univ g).map (qLinearMap w v) =
      poissonIntensity Set.univ fun z => |cross v w| * g (z 0 • w + z 1 • v)

/-- The extremal directions `w, v` of a proper cone `Q` form a basis of `ℝ²`: `w × v ≠ 0`. If
`w × v = 0`, `Q = {aw + bv}` lies in the line `{x | w × x = 0}`, which has empty interior. -/
lemma cross_ne_zero_of_isExtremalPair {Q : Set Plane} {w v : Plane} (hQ : IsProperCone Q)
    (hwv : IsExtremalPair Q w v) : cross w v ≠ 0 := by
  intro hc
  obtain ⟨hw, -, hQdef⟩ := hwv
  have hline : ∀ x ∈ Q, cross w x = 0 := by
    intro x hx
    rw [hQdef] at hx
    obtain ⟨a, b, -, -, rfl⟩ := hx
    have : cross w (a • w + b • v) = b * cross w v := by
      simp only [cross, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    rw [this, hc, mul_zero]
  obtain ⟨p, hp⟩ := hQ.2.2.1
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hp)
  set u : Plane := pt (-(w 1)) (w 0) with hu
  have hwu : cross w u = w 0 ^ 2 + w 1 ^ 2 := by simp only [cross, hu, pt_zero, pt_one]; ring
  have hw0 : w 0 ^ 2 + w 1 ^ 2 ≠ 0 := by
    intro h0
    have hn : ‖w‖ = Real.sqrt (w 0 ^ 2 + w 1 ^ 2) := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
    rw [hn, h0, Real.sqrt_zero] at hw
    exact zero_ne_one hw
  obtain ⟨t, ht, htu⟩ : ∃ t : ℝ, 0 < t ∧ t * ‖u‖ < ε := by
    refine ⟨ε / (2 * (‖u‖ + 1)), by positivity, ?_⟩
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith [mul_nonneg hε.le (norm_nonneg u)]
  have hq : p + t • u ∈ Q := hball (by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.le]
    exact htu)
  have h1 := hline _ (interior_subset hp)
  have h2 := hline _ hq
  have hsum : cross w (p + t • u) = cross w p + t * cross w u := by
    simp only [cross, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  rw [hsum, h1, hwu, zero_add] at h2
  exact mul_ne_zero ht.ne' hw0 h2

/-- The intensity `h(x) dx` of a continuous `h` gives finite mass to every closed box. -/
lemma poissonIntensity_rect_lt_top {h : Plane → ℝ} (hh : Continuous h) (a b : Plane) :
    poissonIntensity Set.univ h (rect a b) < ⊤ := by
  rw [poissonIntensity_apply _ _ (isClosed_rect a b).measurableSet, Set.inter_univ]
  exact setLIntegral_lt_top_of_isCompact (isCompact_rect a b).measure_lt_top.ne (isCompact_rect a b)
    (continuous_real_toNNReal.comp hh)

/-- **Lemma 3.1, corrected** (`lemma:nds-change-of-variables`;
statement `Lemma31NDSChangeOfVariablesCorrectedStmt`) from the law step and the change of variables. -/
theorem lemma31Corrected_of_steps (hL : Lemma31LawStep.{u, u'}) (hI : Lemma31ImageIntensityStep) :
    Lemma31NDSChangeOfVariablesCorrectedStmt.{u, u'} := by
  intro Q w v hQ hwv g hg hg0 Ω _ P _ X hX Ω' _ P' _ Y hY A hA
  have hc : cross w v ≠ 0 := cross_ne_zero_of_isExtremalPair hQ hwv
  have hLm : Measurable (qLinearMap w v) := measurable_qLinearMap hc
  have hLi : Function.Injective (qLinearMap w v) := injective_qLinearMap hc
  refine ⟨fun ω => qLongestChain_eq_longestChain_image hwv hc _, ?_⟩
  have hLX := hX.image hLm hLi
  rw [hI w v hc g hg hg0] at hLX
  have himg : (fun ω => longestChain (qLinearMap w v '' (X ω ∩ A))) =
      fun ω => longestChain (qLinearMap w v '' X ω ∩ qLinearMap w v '' A) := by
    funext ω
    rw [Set.image_inter hLi]
  rw [himg]
  have he : Continuous (qLinearEquiv hc) := (qLinearEquiv hc).toContinuousLinearEquiv.continuous
  have hLA : MeasurableSet (qLinearMap w v '' A) := by
    rw [← coe_qLinearEquiv_symm hc, LinearEquiv.image_symm_eq_preimage]
    exact he.measurable hA
  have hcont : Continuous fun z : Plane => |cross v w| * g (z 0 • w + z 1 • v) :=
    continuous_const.mul (hg.comp (he.congr (qLinearEquiv_apply hc)))
  exact hL Ω P (fun ω => qLinearMap w v '' X ω) Ω' P' Y _ hLX hY
    (fun a b => poissonIntensity_rect_lt_top hcont a b) _ hLA

end ParetoPeeling
