import ParetoPeeling.Steps.Sec3.Prop31
import ParetoPeeling.Steps.Sec4.Lemma42

/-! # Reduction of Lemma 4.3 (`lemma:boundary-continuity`, boundary Hölder estimate) to its steps

Lemma 4.3 in its corrected form (`Lemma43BoundaryContinuityCorrectedStmt`, corrected: the threshold in `n`
depends on `δ`), proof in Section 4.4.

Fix `x₀ ∈ ∂U`. By compatibility there is `p ∈ 𝒩*` with `Q_p ∈ 𝒞(U, x₀)`, so `(x₀ + Q_p) ∩ U = ∅` as
`U` is open. Put `Q = Q_p`, `L = L_Q` (eq. `eq:q-linear-map`) and `c = L(x₀)`. The proof of the paper
(Step 1 for `Q = [0, ∞)²`, Step 2 for a general `Q_p` through `L_Q`) gives, pathwise, for `x ∈ B(x₀, δ)`,
`u_n(x) ≤ s^{-Q}_{X_{nf}}(x) ≤ ℓ^{-Q}((x + Q) ∩ X_{nf}) = ℓ(L((x + Q) ∩ X_{nf}))
  ≤ max(ℓ(L(X_{nf}) ∩ K_δ), ℓ(L(X_{nf}) ∩ K'_δ))`
(Proposition 4.1 with `-p ∈ 𝒩*`, `Q_{-p} = -Q_p`, eq. `eq:negation-thing`; eq. `eq:q-longest-chain`; the order
isomorphism `L`; eq. `eq:key_inclusion_boundary_estimate`; the chain-splitting claim), where, in the
coordinates of `L`, `K_δ = c + [-Mδ, 0] × [-Mδ, R]`, `K'_δ = c + [-Mδ, R] × [-Mδ, 0]`. Then Proposition 3.1,
applied to the image processes `L(X_{nf})` (mapping theorem), bounds `limsup_n n^{-1/2} ℓ(L(X_{nf}) ∩ K_δ)`
by `2 (J sup_U f)^{1/2} (Mδ(R + M))^{1/2}`, `J = |det L^{-1}|`, which is `< A (sup_U f)^{1/2} √δ` for
`A = 2 (J M (R + M))^{1/2} + 1`.

**Deviations from the printed proof.**
* The paper's `D = max(D₁, D₂)` is replaced by a bound `R` of `L(U) - c` (`U` is bounded). Any
  `R ≥ D` works in the argument, and `R` does not depend on `δ` (the paper uses that `D` stays bounded).
* Proposition 4.2 (`u_n = 0` off `U`) is not used: the points of `X_{nf}` lie a.s. in `U`, so for every
  `x ∈ B(x₀, δ)` (in `U` or not) the chains of `(x + Q) ∩ X_{nf}` lie in `L^{-1}(K_δ ∪ K'_δ)`.
* Proposition 3.1 is applied to the image processes `L_{Q_p}(X_{nf})` for every `p ∈ 𝒩*` (countable,
  `PlanarNorm.countable_cornerSet`), on one event not depending on `x₀` or `δ`, not through
  Lemma 3.1 (an equality in law).
* The chain inequality uses the closed cone, `s^{-Q}_A(x) ≤ ℓ^{-Q}((x + Q) ∩ A)`, which is the inequality of
  eq. `eq:q-longest-chain`; the paper writes `x + int(Q)`.

Steps (proved in `ParetoPeeling.Proofs.Sec4.BoundaryContinuity`):
* `Lemma43SupportingFlatConeStep`;
* `Lemma43DepthConeChainStep`: `s^{Q_{-p}}_A(x) ≤ ℓ^{Q_p}(A ∩ (x + Q_p))`;
* `Lemma43KeyInclusionStep`: eq. `eq:key_inclusion_boundary_estimate` in the coordinates of `L_{Q_p}`;
* `Lemma43ChainSplitStep`: a chain in `K_δ ∪ K'_δ` lies in `K_δ` or in `K'_δ`;
* `Lemma43ImageIntensityStep`: the image intensity of `n f 1_U` under `L_{Q_p}` is `n g` with `g ≤ J sup_U f`;
* `Lemma43BoundaryConditionStep`: Step 3, `u_* = u^* = 0` at `x₀` from the local bounds;
* reused from Lemma 4.2: `Lemma42ChainChangeOfVariablesStep` (`ℓ^{Q_p}(A) = ℓ(L_{Q_p}(A))`) and
  `Lemma42LinearBijectionStep` (`L_{Q_p}` is a measurable injection).
-/

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Pointwise

namespace ParetoPeeling

universe u

/-! ## The steps -/

/-- **Step of Lemma 4.3** ("we can fix a `Q̃ ∈ 𝒞(U, x₀)` and a
`p ∈ 𝒩*` such that `Q_p ⊆ Q̃`. Notice that the inclusion `Q_p ⊆ Q̃` implies that `Q_p ∈ 𝒞(U, x₀)`"), in the form used
by the proof: for `U` open and compatible with `φ` and `x₀ ∈ ∂U`, there is `p ∈ 𝒩*` with `(x₀ + Q_p) ∩ U = ∅`. -/
def Lemma43SupportingFlatConeStep : Prop :=
  ∀ (φ : PlanarNorm) (U : Set Plane), IsOpen U → IsCompatible φ U →
    ∀ x₀ ∈ frontier U, ∃ p ∈ φ.cornerSet, (x₀ +ᵥ φ.flatCone p) ∩ U = ∅

/-- **Step of Lemma 4.3** (with `-Q_p = Q_{-p}`, eq.
`eq:negation-thing`, and the inequality `s^{Q}_A(x) ≤ ℓ^{Q}((x - Q) ∩ A)` of eq. `eq:q-longest-chain`):
for `p ∈ 𝒩*`, the depth of `Q_{-p}`-nondominated sorting at `x` is at most the length of a longest `Q_p`-chain
of `A ∩ (x + Q_p)` (a `Q_p`-chain is a `-Q_p`-chain read backwards). -/
def Lemma43DepthConeChainStep : Prop :=
  ∀ (φ : PlanarNorm), ∀ p ∈ φ.cornerSet, ∀ (A : Set Plane) (x : Plane),
    qndsDepth (φ.flatCone (-p)) A x ≤ qLongestChain (φ.flatCone p) (A ∩ (x +ᵥ φ.flatCone p))

/-- **Step of Lemma 4.3** (eq. `eq:key_inclusion_boundary_estimate`,
in the coordinates `z = L_{Q_p}(y)` of Step 2): for `p ∈ 𝒩*` there is `M > 0` (a bound for
`L_{Q_p}`) such that, for `U` bounded with `(x₀ + Q_p) ∩ U = ∅`, there is `R ≥ 0` (a bound for `L_{Q_p}(U - x₀)`)
such that for all `δ > 0` and `x ∈ B(x₀, δ)`, with `c = L_{Q_p}(x₀)`,
`L_{Q_p}((x + Q_p) ∩ U) ⊆ K_δ ∪ K'_δ`, `K_δ = c + [-Mδ, 0] × [-Mδ, R]`, `K'_δ = c + [-Mδ, R] × [-Mδ, 0]`
(the rectangles, with the paper's `D` replaced by `R ≥ D`). -/
def Lemma43KeyInclusionStep : Prop :=
  ∀ (φ : PlanarNorm), ∀ p ∈ φ.cornerSet, ∃ M : ℝ, 0 < M ∧
    ∀ (U : Set Plane) (x₀ : Plane), Bornology.IsBounded U → (x₀ +ᵥ φ.flatCone p) ∩ U = ∅ →
      ∃ R : ℝ, 0 ≤ R ∧ ∀ δ : ℝ, 0 < δ → ∀ x ∈ Metric.closedBall x₀ δ,
        qLinearMap (φ.flatW p) (φ.flatV p) '' ((x +ᵥ φ.flatCone p) ∩ U) ⊆
          rect (qLinearMap (φ.flatW p) (φ.flatV p) x₀ - pt (M * δ) (M * δ))
              (qLinearMap (φ.flatW p) (φ.flatV p) x₀ + pt 0 R) ∪
            rect (qLinearMap (φ.flatW p) (φ.flatV p) x₀ - pt (M * δ) (M * δ))
              (qLinearMap (φ.flatW p) (φ.flatV p) x₀ + pt R 0)

/-- **Step of Lemma 4.3** ("if `{x₁, …, x_m} ⊆ P_δ` is an increasing
chain, then either `{x₁, …, x_m} ⊆ K_δ` or `{x₁, …, x_m} ⊆ K'_δ`"), for the coordinate order of `ℝ²`: for
`K = a + [-η, 0] × [-η, R]`, `K' = a + [-η, R] × [-η, 0]` with `R ≥ 0` and `S ⊆ K ∪ K'`,
`ℓ(S) ≤ max(ℓ(S ∩ K), ℓ(S ∩ K'))`. -/
def Lemma43ChainSplitStep : Prop :=
  ∀ (a : Plane) (η R : ℝ) (S : Set Plane), 0 ≤ R →
    S ⊆ rect (a - pt η η) (a + pt 0 R) ∪ rect (a - pt η η) (a + pt R 0) →
      longestChain S ≤
        max (longestChain (S ∩ rect (a - pt η η) (a + pt 0 R))) (longestChain (S ∩ rect (a - pt η η) (a + pt R 0)))

/-- **Step of Lemma 4.3** (change of variables, "`X'` is a Poisson
process of intensity `n |v_p × w_p| f_Q`"): for `p ∈ 𝒩*` there is `J > 0`
(`J = |det L_{Q_p}^{-1}|`) such that, for `U` open and `f` admissible, the image under `L_{Q_p}` of the intensity
`n f(x) dx` on `U` is `n g(z) dz` on `ℝ²`, for every `n`, with `g ≥ 0`, `g ≤ J sup_U f` and `g ∈ L^∞_loc(ℝ²)`.
(One may take `g = J 1_{L_{Q_p}(U)} f ∘ L_{Q_p}^{-1}`.) The bound `g ≤ J sup_U f` gives the factor
`(sup_U f)^{1/2}` of eq. `eq:holder_estimate` with a constant independent of `f`. -/
def Lemma43ImageIntensityStep : Prop :=
  ∀ (φ : PlanarNorm), ∀ p ∈ φ.cornerSet, ∃ J : ℝ, 0 < J ∧
    ∀ (U : Set Plane) (f : Plane → ℝ), IsOpen U → IsAdmissibleDensity U f →
      ∃ g : Plane → ℝ, (∀ z, 0 ≤ g z) ∧ (∀ z, g z ≤ J * sSup (f '' U)) ∧
        (∀ K : Set Plane, IsCompact K → MemLp g ⊤ (volume.restrict K)) ∧
        ∀ n : ℕ, (poissonIntensity U fun x => (n : ℝ) * f x).map (qLinearMap (φ.flatW p) (φ.flatV p)) =
          poissonIntensity Set.univ fun z => (n : ℝ) * g z

/-- **Step of Lemma 4.3** (Step 3: "`0 ≤ u_*(x₀) ≤ u^*(x₀) ≤
lim_{δ → 0⁺} C (sup_U f)^{1/2} √δ = 0`"): if `u_n ≥ 0` and, for every `ε > 0`, there is `δ > 0` with `u_n ≤ ε` on
`B(x₀, δ)` for all large `n`, then the half-relaxed limits (eqs. `eq:upper-half-relaxed`, `eq:lower-half-relaxed`)
vanish at `x₀`. -/
def Lemma43BoundaryConditionStep : Prop :=
  ∀ (u : ℕ → Plane → ℝ) (x₀ : Plane), (∀ n y, 0 ≤ u n y) →
    (∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop, ∀ y ∈ Metric.closedBall x₀ δ, u n y ≤ ε) →
      upperHalfRelaxedLimit u x₀ = 0 ∧ lowerHalfRelaxedLimit u x₀ = 0

/-! ## Arithmetic of the constants -/

/-- Lebesgue measure of the closed rectangle `[a, b]`. -/
lemma volume_rect (a b : Plane) : volume (rect a b) = ENNReal.ofReal (b 0 - a 0) * ENNReal.ofReal (b 1 - a 1) := by
  have h : rect a b = {z : Plane | z 0 ∈ Icc (a 0) (b 0) ∧ z 1 ∈ Icc (a 1) (b 1)} := by
    ext z; simp only [rect, mem_setOf_eq, mem_Icc, and_assoc]
  rw [h, volume_coordBox measurableSet_Icc measurableSet_Icc, Real.volume_Icc, Real.volume_Icc]

/-- The constant of eq. `eq:rectilinear_boundary_estimate` is below the one of eq. `eq:holder_estimate`:
if `g ≤ J S` and `|K| ≤ Mδ (R + Mδ)` with `0 < δ < 1`, then
`2 (sup_K g)^{1/2} |K|^{1/2} < (2 (J M (R + M))^{1/2} + 1) S^{1/2} δ^{1/2}`. -/
lemma two_mul_iSup_rpow_mul_volume_rpow_lt {J M R S δ : ℝ} (hJ : 0 < J) (hM : 0 < M) (hR : 0 ≤ R) (hS : 0 < S)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) {g : Plane → ℝ} (hg : ∀ z, g z ≤ J * S) {K : Set Plane}
    (hK : volume K ≤ ENNReal.ofReal (M * δ) * ENNReal.ofReal (R + M * δ)) :
    2 * (⨆ z ∈ K, ENNReal.ofReal (g z)) ^ (1 / 2 : ℝ) * volume K ^ (1 / 2 : ℝ) <
      ENNReal.ofReal ((2 * Real.sqrt (J * (M * (R + M))) + 1) * Real.sqrt S * Real.sqrt δ) := by
  have h1 : (⨆ z ∈ K, ENNReal.ofReal (g z)) ≤ ENNReal.ofReal (J * S) :=
    iSup₂_le fun z _ => ENNReal.ofReal_le_ofReal (hg z)
  have h2 : volume K ≤ ENNReal.ofReal (M * δ * (R + M)) := by
    refine hK.trans ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (by nlinarith) (by positivity))
  have hJS : 0 ≤ J * S := by positivity
  have hMR : 0 ≤ M * δ * (R + M) := by positivity
  calc 2 * (⨆ z ∈ K, ENNReal.ofReal (g z)) ^ (1 / 2 : ℝ) * volume K ^ (1 / 2 : ℝ)
      ≤ 2 * ENNReal.ofReal (J * S) ^ (1 / 2 : ℝ) * ENNReal.ofReal (M * δ * (R + M)) ^ (1 / 2 : ℝ) := by
        gcongr
    _ = ENNReal.ofReal (2 * (Real.sqrt (J * S) * Real.sqrt (M * δ * (R + M)))) := by
        rw [ENNReal.ofReal_rpow_of_nonneg hJS (by norm_num), ENNReal.ofReal_rpow_of_nonneg hMR (by norm_num),
          ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, mul_assoc, ← ENNReal.ofReal_mul (Real.sqrt_nonneg _),
          ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat]
    _ < ENNReal.ofReal ((2 * Real.sqrt (J * (M * (R + M))) + 1) * Real.sqrt S * Real.sqrt δ) := by
        have hpos : 0 < Real.sqrt S * Real.sqrt δ := mul_pos (Real.sqrt_pos.2 hS) (Real.sqrt_pos.2 hδ0)
        have heq : Real.sqrt (J * S) * Real.sqrt (M * δ * (R + M)) =
            Real.sqrt (J * (M * (R + M))) * (Real.sqrt S * Real.sqrt δ) := by
          rw [← Real.sqrt_mul hJS, ← Real.sqrt_mul hS.le,
            ← Real.sqrt_mul (by positivity : (0 : ℝ) ≤ J * (M * (R + M)))]
          congr 1; ring
        refine (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 ?_
        rw [heq]
        nlinarith [Real.sqrt_nonneg (J * (M * (R + M)))]

/-- From `n^{-1/2} h ≤ a √δ` and `n ≥ 1`: `h ≤ a √(δ n)`. -/
lemma le_mul_sqrt_mul_of_rpow_neg_half_mul_le {h a δ : ℝ} {n : ℕ} (hn : 1 ≤ n) (hδ : 0 ≤ δ)
    (H : (n : ℝ) ^ (-(1 / 2 : ℝ)) * h ≤ a * Real.sqrt δ) : h ≤ a * Real.sqrt (δ * n) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hsq : (n : ℝ) ^ (-(1 / 2 : ℝ)) = (Real.sqrt n)⁻¹ := by
    rw [Real.sqrt_eq_rpow, Real.rpow_neg hn0.le]
  rw [hsq, inv_mul_le_iff₀ (Real.sqrt_pos.2 hn0)] at H
  rw [Real.sqrt_mul hδ]
  linarith [H, show Real.sqrt n * (a * Real.sqrt δ) = a * (Real.sqrt δ * Real.sqrt n) by ring]

/-! ## The reduction -/

/-- **Lemma 4.3, corrected** (`lemma:boundary-continuity`, with the
threshold in `n` depending on `δ`), from Proposition 4.1 (`Prop41CompareToNDSStmt`, applied with `-p`),
Proposition 3.1 (`Prop31LongestChainStmt`, applied to the image processes `L_{Q_p}(X_{nf})`, `p ∈ 𝒩*`) and the steps
above. The constant is `A_{φ,U,x₀} = 2 (J M (R + M))^{1/2} + 1` for the `p = p(x₀)` of
`Lemma43SupportingFlatConeStep` and the constants `J, M, R` of the steps; it depends on `φ, U, x₀` only. -/
theorem lemma43Corrected_of_steps (h41 : Prop41CompareToNDSStmt) (h31 : Prop31LongestChainStmt.{u})
    (hSup : Lemma43SupportingFlatConeStep) (hD : Lemma43DepthConeChainStep)
    (hC : Lemma42ChainChangeOfVariablesStep) (hK : Lemma43KeyInclusionStep) (hP : Lemma43ChainSplitStep)
    (hL : Lemma42LinearBijectionStep) (hI : Lemma43ImageIntensityStep) (hB : Lemma43BoundaryConditionStep) :
    Lemma43BoundaryContinuityCorrectedStmt.{u} := by
  intro φ U hUb hU _hPE hcomp
  choose! pp hpp hppU using hSup φ U hU hcomp
  choose! M hM hMinc using hK φ
  choose! J hJ hJimg using hI φ
  choose! R hR0 hRinc using fun x₀ (hx₀ : x₀ ∈ frontier U) =>
    hMinc (pp x₀) (hpp x₀ hx₀) U x₀ hUb (hppU x₀ hx₀)
  set A : Plane → ℝ := fun x₀ => 2 * Real.sqrt (J (pp x₀) * (M (pp x₀) * (R x₀ + M (pp x₀)))) + 1 with hAdef
  refine ⟨A, fun x₀ _ => by positivity, ?_⟩
  intro f hf Ω _ P _ X hX
  choose! g hg0 hgle hgloc hgmap using fun p (hp : p ∈ φ.cornerSet) => hJimg p hp U f hU hf
  set Y : Plane → ℕ → Ω → Set Plane := fun p n ω => qLinearMap (φ.flatW p) (φ.flatV p) '' X n ω with hYdef
  have hY : ∀ p ∈ φ.cornerSet, ∀ n : ℕ,
      IsPoissonPointProcess P (Y p n) (poissonIntensity Set.univ fun z => (n : ℝ) * g p z) :=
    fun p hp n => by rw [← hgmap p hp n]; exact (hX n).image (hL φ p hp).1 (hL φ p hp).2
  have hsub : ∀ᵐ ω ∂P, ∀ n, X n ω ⊆ U := ae_all_iff.2 fun n =>
    ((hX n).ae_inter_eq_empty_of_measure_eq_zero hU.measurableSet.compl (by
      rw [poissonIntensity_apply _ _ hU.measurableSet.compl, compl_inter_self]; simp)).mono
      fun ω hω => by rwa [← sdiff_eq, sdiff_eq_empty] at hω
  have hfin : ∀ᵐ ω ∂P, ∀ n, (X n ω).Finite := ae_all_iff.2 fun n =>
    ((hX n).ae_finite_inter MeasurableSet.univ (hf.poissonIntensity_lt_top hUb n univ)).mono
      fun ω hω => by rwa [inter_univ] at hω
  have h31all := (ae_ball_iff φ.countable_cornerSet).2 fun p hp =>
    h31 (g p) (hg0 p hp) (hgloc p hp) Ω P (Y p) (hY p hp)
  filter_upwards [h31all, hsub, hfin] with ω h31ω hsubω hfinω
  set S := sSup (f '' U) with hSdef
  -- the rescaled bound, for each `x₀ ∈ ∂U` and `δ ∈ (0, 1)`
  have hres : ∀ x₀ ∈ frontier U, ∀ δ ∈ Ioo (0 : ℝ) 1, ∀ᶠ n : ℕ in atTop, 1 ≤ n ∧
      ∀ x ∈ Metric.closedBall x₀ δ, rescaledHeight φ n (X n ω) x ≤ A x₀ * Real.sqrt S * Real.sqrt δ := by
    intro x₀ hx₀ δ hδ
    have hUne : U.Nonempty := by
      by_contra h
      rw [not_nonempty_iff_eq_empty] at h
      simp [h] at hx₀
    obtain ⟨y₀, hy₀⟩ := hUne
    have hSpos : 0 < S := by
      obtain ⟨Cf, hCf⟩ := hf.1
      exact (hf.2.1 y₀ hy₀).trans_le
        (le_csSup ⟨Cf, by rintro _ ⟨y, hy, rfl⟩; exact hCf y hy⟩ (mem_image_of_mem f hy₀))
    set p := pp x₀ with hpdef
    have hp : p ∈ φ.cornerSet := hpp x₀ hx₀
    set L := qLinearMap (φ.flatW p) (φ.flatV p) with hLdef
    set c := L x₀ with hcdef
    set η := M p * δ with hηdef
    set K := rect (c - pt η η) (c + pt 0 (R x₀)) with hKdef
    set K' := rect (c - pt η η) (c + pt (R x₀) 0) with hK'def
    have hpt : ∀ (n : ℕ), ∀ x ∈ Metric.closedBall x₀ δ,
        height φ (X n ω) x ≤ longestChain (Y p n ω ∩ K) ∨ height φ (X n ω) x ≤ longestChain (Y p n ω ∩ K') := by
      intro n x hx
      have hsubKK : L '' (X n ω ∩ (x +ᵥ φ.flatCone p)) ⊆ K ∪ K' :=
        (image_mono (show X n ω ∩ (x +ᵥ φ.flatCone p) ⊆ (x +ᵥ φ.flatCone p) ∩ U from
          fun y hy => ⟨hy.2, hsubω n hy.1⟩)).trans (hRinc x₀ hx₀ δ hδ.1 x hx)
      have hYsub : L '' (X n ω ∩ (x +ᵥ φ.flatCone p)) ⊆ Y p n ω := image_mono inter_subset_left
      have key : height φ (X n ω) x ≤ max (longestChain (Y p n ω ∩ K)) (longestChain (Y p n ω ∩ K')) :=
        calc height φ (X n ω) x ≤ qndsDepth (φ.flatCone (-p)) (X n ω) x :=
              h41 φ _ (hfinω n) (-p) (PlanarNorm.neg_mem_cornerSet_iff.2 hp) x
          _ ≤ qLongestChain (φ.flatCone p) (X n ω ∩ (x +ᵥ φ.flatCone p)) := hD φ p hp _ x
          _ = longestChain (L '' (X n ω ∩ (x +ᵥ φ.flatCone p))) := hC φ p hp _
          _ ≤ max (longestChain (L '' (X n ω ∩ (x +ᵥ φ.flatCone p)) ∩ K))
                (longestChain (L '' (X n ω ∩ (x +ᵥ φ.flatCone p)) ∩ K')) :=
              hP c η (R x₀) _ (hR0 x₀ hx₀) hsubKK
          _ ≤ max (longestChain (Y p n ω ∩ K)) (longestChain (Y p n ω ∩ K')) :=
              max_le_max (longestChain_mono (inter_subset_inter_left _ hYsub))
                (longestChain_mono (inter_subset_inter_left _ hYsub))
      exact le_max_iff.1 key
    set γ := A x₀ * Real.sqrt S * Real.sqrt δ with hγdef
    have hγ0 : 0 ≤ γ := by positivity
    have hlt : ∀ B ∈ ({K, K'} : Set (Set Plane)),
        ∀ᶠ n : ℕ in atTop, (longestChain (Y p n ω ∩ B) : ℝ≥0∞) / (n : ℝ≥0∞) ^ (1 / 2 : ℝ) < ENNReal.ofReal γ := by
      intro B hB
      have hvol : volume B ≤ ENNReal.ofReal η * ENNReal.ofReal (R x₀ + η) := by
        rcases hB with rfl | hB
        · rw [hKdef, volume_rect]
          simp only [PiLp.add_apply, PiLp.sub_apply, pt_zero, pt_one]
          ring_nf; exact le_rfl
        · rw [mem_singleton_iff.1 hB, hK'def, volume_rect, mul_comm]
          simp only [PiLp.add_apply, PiLp.sub_apply, pt_zero, pt_one]
          ring_nf; exact le_rfl
      have hBrect : B ∈ coordRectangles := by
        rcases hB with rfl | hB
        · exact rect_mem_coordRectangles _ _
        · rw [mem_singleton_iff.1 hB]; exact rect_mem_coordRectangles _ _
      exact eventually_lt_of_limsup_lt ((h31ω p hp B hBrect).1.trans_lt
        (two_mul_iSup_rpow_mul_volume_rpow_lt (hJ p hp) (hM p hp) (hR0 x₀ hx₀) hSpos hδ.1 hδ.2
          (hgle p hp) hvol))
    filter_upwards [hlt K (by simp), hlt K' (by simp), eventually_ge_atTop 1] with n hnK hnK' hn1
    refine ⟨hn1, fun x hx => ?_⟩
    rcases hpt n x hx with h | h
    · have := rpow_neg_half_mul_toNat_le h hn1 ENNReal.ofReal_ne_top hnK
      rw [ENNReal.toReal_ofReal hγ0] at this
      exact this
    · have := rpow_neg_half_mul_toNat_le h hn1 ENNReal.ofReal_ne_top hnK'
      rw [ENNReal.toReal_ofReal hγ0] at this
      exact this
  refine ⟨fun x₀ hx₀ δ hδ => (hres x₀ hx₀ δ hδ).mono fun n hn x hx =>
    le_mul_sqrt_mul_of_rpow_neg_half_mul_le hn.1 hδ.1.le (hn.2 x hx), fun x₀ hx₀ => ?_⟩
  refine hB _ x₀ (fun n y => mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _) (Nat.cast_nonneg _))
    fun ε hε => ?_
  set a := A x₀ * Real.sqrt S with hadef
  have ha : 0 ≤ a := by positivity
  set δ := min (1 / 2 : ℝ) ((ε / (a + 1)) ^ 2) with hδdef
  have hδ0 : 0 < δ := lt_min (by norm_num) (pow_pos (div_pos hε (by positivity)) 2)
  have hδ1 : δ < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have haδ : a * Real.sqrt δ ≤ ε := by
    have hsq : Real.sqrt δ ≤ ε / (a + 1) := by
      calc Real.sqrt δ ≤ Real.sqrt ((ε / (a + 1)) ^ 2) := Real.sqrt_le_sqrt (min_le_right _ _)
        _ = ε / (a + 1) := Real.sqrt_sq (div_pos hε (by positivity)).le
    calc a * Real.sqrt δ ≤ (a + 1) * (ε / (a + 1)) :=
          mul_le_mul (by linarith) hsq (Real.sqrt_nonneg _) (by positivity)
      _ = ε := by field_simp
  exact ⟨δ, hδ0, (hres x₀ hx₀ δ ⟨hδ0, hδ1⟩).mono fun n hn y hy => (hn.2 y hy).trans haδ⟩

end ParetoPeeling
