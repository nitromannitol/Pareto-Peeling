import ParetoPeeling.Statements.Section3
import ParetoPeeling.Statements.Section4
import ParetoPeeling.Infra.NormGeometry

/-! # Reduction of Lemma 4.2 (`lemma:l-inf-estimate`, the `L^∞` estimate) to its steps

Lemma 4.2: if `φ` has a boundary facet
(eq. `eq:linear-assumption`) and `U` is bounded, then `limsup_n sup_{ℝ²} ū_n ≤ C` almost surely, for a constant
`C = C_{φ,f,U}`.

The proof compares with nondominated sorting. Fix `p ∈ 𝒩*` (nonempty by eq. `eq:facets_characterize`,
`PlanarNorm.hasBoundaryFacet_iff_cornerSet_nonempty`), the flat cone `Q = Q_p` and the linear bijection
`L = L_{Q_p}` (eq. `eq:q-linear-map`). Then, pathwise,
`u_n(x) ≤ s^{Q_p}_{X_{nf}}(x) ≤ ℓ^{Q_p}(X_{nf}) = ℓ(L(X_{nf})) = ℓ(L(X_{nf}) ∩ B')`
(Proposition 4.1, eq. `eq:q-longest-chain`, the order isomorphism `L`, and `L(U) ⊆ B'` for a bounded
coordinate rectangle `B'`, the "rhombus" `B = L^{-1}(B') ⊇ U`), and Proposition 3.1 applies to the
Poisson processes `L(X_{nf})` of intensity `n g`, `g = |det L^{-1}| 1_{L(U)} f ∘ L^{-1}` (mapping theorem).

**Route through the image process, not Lemma 3.1.** The paper concludes "by Proposition 3.1 and Lemma 3.1".
Lemma 3.1 gives an equality in law for each `n`, which does not transfer an almost sure `limsup`; and its
hypothesis `g ∈ C(ℝ²)` fails for `f` extended by `0` outside `U`.
The reduction uses instead the pathwise identity `ℓ^Q(A) = ℓ(L(A))` (the first equality of
Lemma 3.1) and applies Proposition 3.1 to the image processes `L(X_{nf})` (`IsPoissonPointProcess.image`) on the same probability space.

Steps (all deterministic or measure-theoretic; proved in `ParetoPeeling.Proofs.Sec4.LInfEstimate`):
* `Lemma42DepthLongestChainStep`: `s^{Q_p}_A ≤ ℓ^{Q_p}(A)` (the inequality of eq. `eq:q-longest-chain`,
  that the proof uses);
* `Lemma42ChainChangeOfVariablesStep`: `ℓ^{Q_p}(A) = ℓ(L_{Q_p}(A))` (the first equality of Lemma 3.1);
* `Lemma42ParallelogramStep`: `L_{Q_p}(U)` lies in a bounded coordinate rectangle `B'`;
* `Lemma42LinearBijectionStep`: `L_{Q_p}` is measurable and injective ("linear bijection");
* `Lemma42ImageIntensityStep`: the image of the intensity `nf(x) dx` on `U` under `L_{Q_p}` is `n g(z) dz` for a
  non-negative bounded `g ∈ L^∞_loc` (change of variables, implicit).
-/

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal

namespace ParetoPeeling

universe u

/-! ## Two facts on Poisson point processes -/

namespace IsPoissonPointProcess

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Set Plane} {μ : Measure Plane}

/-- **Mapping theorem** for an injective measurable map (Kingman, *Poisson processes*, Section 2.3, for injective
maps): the image `L(X)` of a Poisson point process `X` of mean measure `μ` is a Poisson point process of mean
measure `L_* μ`, since `#(L(X) ∩ B) = #(X ∩ L^{-1}(B))`. -/
theorem image (h : IsPoissonPointProcess P X μ) {L : Plane → Plane} (hLm : Measurable L)
    (hLi : Function.Injective L) : IsPoissonPointProcess P (fun ω => L '' X ω) (μ.map L) := by
  have key : ∀ (B : Set Plane) (ω : Ω), (L '' X ω ∩ B).encard = (X ω ∩ L ⁻¹' B).encard := fun B ω => by
    rw [← image_inter_preimage, hLi.encard_image]
  have hmap : ∀ B, MeasurableSet B → μ.map L B = μ (L ⁻¹' B) := fun B hB => Measure.map_apply hLm hB
  refine ⟨fun B hB hμB => ?_, fun B hB hμB => ?_, fun k B hB hμB hdisj => ?_⟩
  · simp only [key]
    exact h.measurable_encard_inter _ (hLm hB) (by rwa [← hmap B hB])
  · simp only [key, hmap B hB]
    exact h.hasLaw_encard_inter _ (hLm hB) (by rwa [← hmap B hB])
  · simp only [key]
    exact h.iIndepFun_encard_inter k (fun i => L ⁻¹' B i) (fun i => hLm (hB i))
      (fun i => by rw [← hmap _ (hB i)]; exact hμB i) (fun i j hij => (hdisj hij).preimage L)

/-- A Poisson point process a.s. has no point in a measurable set of mean measure `0`. -/
theorem ae_inter_eq_empty_of_measure_eq_zero (h : IsPoissonPointProcess P X μ) {B : Set Plane}
    (hB : MeasurableSet B) (hμB : μ B = 0) : ∀ᵐ ω ∂P, X ω ∩ B = ∅ := by
  have hlaw := h.hasLaw_encard_inter B hB (by rw [hμB]; exact ENNReal.zero_lt_top)
  have h0 : P {ω | (X ω ∩ B).encard ≠ 0} = 0 := by
    rw [hlaw.measure_eq (p := fun n : ℕ∞ => n ≠ 0) (MeasurableSet.of_discrete),
      Measure.map_apply (Measurable.of_discrete) (MeasurableSet.of_discrete), hμB, ENNReal.toNNReal_zero,
      poissonMeasure_zero]
    simp
  rw [ae_iff]
  simpa [Set.encard_eq_zero] using h0

end IsPoissonPointProcess

/-! ## The steps -/

/-- **Step of Lemma 4.2** (the inequality `s^{Q}_A(x) ≤ ℓ^{Q}(A)` of eq. `eq:q-longest-chain`,
`s^Q_A(x) = ℓ^Q((x - Q) ∩ A)`): for `p ∈ 𝒩*`, the
depth function of `Q_p`-nondominated sorting is at most the length of a longest `Q_p`-chain, for every `A ⊆ ℝ²`. -/
def Lemma42DepthLongestChainStep : Prop :=
  ∀ (φ : PlanarNorm), ∀ p ∈ φ.cornerSet, ∀ (A : Set Plane) (x : Plane),
    qndsDepth (φ.flatCone p) A x ≤ qLongestChain (φ.flatCone p) A

/-- **Step of Lemma 4.2** (the order isomorphism `L_Q(x) ≤ L_Q(y) ⟺ x ≤_Q y`,
and the first equality `ℓ^Q(A) = ℓ(L_Q(A))` of Lemma 3.1): for `p ∈ 𝒩*`, the
longest `Q_p`-chain of `A` has the length of the longest chain of `L_{Q_p}(A)`, `L_{Q_p}(a w_p + b v_p) = (a, b)`. -/
def Lemma42ChainChangeOfVariablesStep : Prop :=
  ∀ (φ : PlanarNorm), ∀ p ∈ φ.cornerSet, ∀ A : Set Plane,
    qLongestChain (φ.flatCone p) A = longestChain (qLinearMap (φ.flatW p) (φ.flatV p) '' A)

/-- **Step of Lemma 4.2** ("we can fix a rhombus `B` with sides parallel
to `v_p` and `w_p`, that is, a set of the form `B = L_{Q_p}^{-1}(B')` for some coordinate rectangle `B'`, such that
`B ⊇ U`"; it is a parallelogram): for `p ∈ 𝒩*` and `U` bounded, `L_{Q_p}(U)` lies in a bounded coordinate rectangle
`B' ∈ 𝓑`. -/
def Lemma42ParallelogramStep : Prop :=
  ∀ (φ : PlanarNorm), ∀ p ∈ φ.cornerSet, ∀ U : Set Plane, Bornology.IsBounded U →
    ∃ B' ∈ coordRectangles, Bornology.IsBounded B' ∧ qLinearMap (φ.flatW p) (φ.flatV p) '' U ⊆ B'

/-- **Step of Lemma 4.2** ("`L_Q` is a linear bijection"): for `p ∈ 𝒩*`,
`L_{Q_p}` is measurable and injective. -/
def Lemma42LinearBijectionStep : Prop :=
  ∀ (φ : PlanarNorm), ∀ p ∈ φ.cornerSet,
    Measurable (qLinearMap (φ.flatW p) (φ.flatV p)) ∧ Function.Injective (qLinearMap (φ.flatW p) (φ.flatV p))

/-- **Step of Lemma 4.2** (change of variables, implicit in the printed proof, where
Proposition 3.1 is applied to the image of `X_{nf}` under `L_{Q_p}`): for `p ∈ 𝒩*`, `U` bounded and open and `f`
admissible, there is a density `g ≥ 0` on `ℝ²`, bounded and in `L^∞_loc(ℝ²)`, such that the image under
`L_{Q_p}` of the intensity `n f(x) dx` on `U` is the intensity `n g(z) dz` on `ℝ²`, for every `n`. (One may take
`g = |det L_{Q_p}^{-1}| 1_{L_{Q_p}(U)} f ∘ L_{Q_p}^{-1}`.) -/
def Lemma42ImageIntensityStep : Prop :=
  ∀ (φ : PlanarNorm), ∀ p ∈ φ.cornerSet, ∀ (U : Set Plane) (f : Plane → ℝ), IsOpen U →
    Bornology.IsBounded U → IsAdmissibleDensity U f →
    ∃ g : Plane → ℝ, (∀ z, 0 ≤ g z) ∧ (∃ M : ℝ, ∀ z, g z ≤ M) ∧
      (∀ K : Set Plane, IsCompact K → MemLp g ⊤ (volume.restrict K)) ∧
      ∀ n : ℕ, (poissonIntensity U fun x => (n : ℝ) * f x).map (qLinearMap (φ.flatW p) (φ.flatV p)) =
        poissonIntensity Set.univ fun z => (n : ℝ) * g z

/-! ## The reduction -/

/-- The real bound behind Lemma 4.2: if `u ≤ ℓ` in `ℕ∞`, `n ≥ 1` and `ℓ / n^{1/2} < b` in `ℝ≥0∞`, then
`n^{-1/2} u ≤ b` in `ℝ` (`u` read as the real number `u.toNat`). -/
lemma rpow_neg_half_mul_toNat_le {u ℓ : ℕ∞} {n : ℕ} {b : ℝ≥0∞} (hu : u ≤ ℓ) (hn : 1 ≤ n) (hb : b ≠ ⊤)
    (hlt : (ℓ : ℝ≥0∞) / (n : ℝ≥0∞) ^ (1 / 2 : ℝ) < b) :
    (n : ℝ) ^ (-(1 / 2 : ℝ)) * (u.toNat : ℝ) ≤ b.toReal := by
  have hn0 : (n : ℝ≥0∞) ^ (1 / 2 : ℝ) ≠ 0 := by
    have : (n : ℝ≥0∞) ≠ 0 := by exact_mod_cast (Nat.one_le_iff_ne_zero.1 hn)
    exact (ENNReal.rpow_pos (pos_iff_ne_zero.2 this) (ENNReal.natCast_ne_top n)).ne'
  have hntop : (n : ℝ≥0∞) ^ (1 / 2 : ℝ) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by norm_num) (ENNReal.natCast_ne_top n)
  have hℓ : ℓ ≠ ⊤ := by
    rintro rfl
    have : ((⊤ : ℕ∞) : ℝ≥0∞) / (n : ℝ≥0∞) ^ (1 / 2 : ℝ) = ⊤ := by
      rw [ENat.toENNReal_top]; exact ENNReal.top_div_of_ne_top hntop
    exact hb (top_le_iff.1 (this ▸ hlt.le))
  obtain ⟨m, rfl⟩ := ENat.ne_top_iff_exists.1 hℓ
  have hum : u.toNat ≤ m := by
    have := ENat.toNat_le_toNat hu (ENat.coe_ne_top m)
    simpa using this
  have hreal : ((m : ℝ≥0∞) / (n : ℝ≥0∞) ^ (1 / 2 : ℝ)).toReal = (m : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
    rw [ENNReal.toReal_div, ← ENNReal.toReal_rpow, ENNReal.toReal_natCast, ENNReal.toReal_natCast,
      Real.rpow_neg (Nat.cast_nonneg n), div_eq_mul_inv]
  have hle := ENNReal.toReal_mono hb hlt.le
  rw [ENat.toENNReal_coe, hreal] at hle
  calc (n : ℝ) ^ (-(1 / 2 : ℝ)) * (u.toNat : ℝ) ≤ (n : ℝ) ^ (-(1 / 2 : ℝ)) * (m : ℝ) :=
        mul_le_mul_of_nonneg_left (by exact_mod_cast hum) (Real.rpow_nonneg (Nat.cast_nonneg n) _)
    _ = (m : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ)) := mul_comm _ _
    _ ≤ b.toReal := hle

/-- **Lemma 4.2** (`lemma:l-inf-estimate`), from Proposition 4.1
(`Prop41CompareToNDSStmt`), Proposition 3.1 (`Prop31LongestChainStmt`, applied to the image processes
`L_{Q_p}(X_{nf})`) and the steps above. The constant is
`C = 2 (sup_{B'} g)^{1/2} |B'|^{1/2} + 1`, which depends on `φ, f, U` only. -/
theorem lemma42_of_steps (h41 : Prop41CompareToNDSStmt) (h31 : Prop31LongestChainStmt.{u})
    (hD : Lemma42DepthLongestChainStep) (hC : Lemma42ChainChangeOfVariablesStep)
    (hR : Lemma42ParallelogramStep) (hL : Lemma42LinearBijectionStep) (hI : Lemma42ImageIntensityStep) :
    Lemma42LInfEstimateStmt.{u} := by
  intro φ U f hφ hU hUb hf
  obtain ⟨p, hp⟩ := PlanarNorm.hasBoundaryFacet_iff_cornerSet_nonempty.1 hφ
  set L := qLinearMap (φ.flatW p) (φ.flatV p) with hLdef
  obtain ⟨B', hB'rect, hB'b, hUB'⟩ := hR φ p hp U hUb
  obtain ⟨hLm, hLi⟩ := hL φ p hp
  obtain ⟨g, hg0, ⟨Mg, hMg⟩, hgloc, hgmap⟩ := hI φ p hp U f hU hUb hf
  set K : ℝ≥0∞ := 2 * (⨆ x ∈ B', ENNReal.ofReal (g x)) ^ (1 / 2 : ℝ) * volume B' ^ (1 / 2 : ℝ) with hK
  have hKtop : K ≠ ⊤ := by
    have hS : (⨆ x ∈ B', ENNReal.ofReal (g x)) ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top (iSup₂_le fun x _ => ENNReal.ofReal_le_ofReal (hMg x))
    refine ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofNat_ne_top ?_) ?_
    · exact ENNReal.rpow_ne_top_of_nonneg (by norm_num) hS
    · exact ENNReal.rpow_ne_top_of_nonneg (by norm_num) hB'b.measure_lt_top.ne
  have hK1 : K + 1 ≠ ⊤ := ENNReal.add_ne_top.2 ⟨hKtop, ENNReal.one_ne_top⟩
  refine ⟨(K + 1).toReal, ENNReal.toReal_pos (ne_of_gt (lt_of_lt_of_le one_pos le_add_self)) hK1, ?_⟩
  intro Ω _ P _ X hX
  set Y : ℕ → Ω → Set Plane := fun n ω => L '' X n ω with hYdef
  have hY : ∀ n : ℕ, IsPoissonPointProcess P (Y n) (poissonIntensity Set.univ fun z => (n : ℝ) * g z) :=
    fun n => by rw [← hgmap n]; exact (hX n).image hLm hLi
  have hsub : ∀ᵐ ω ∂P, ∀ n, X n ω ⊆ U := ae_all_iff.2 fun n =>
    ((hX n).ae_inter_eq_empty_of_measure_eq_zero hU.measurableSet.compl (by
      rw [poissonIntensity_apply _ _ hU.measurableSet.compl, compl_inter_self]; simp)).mono
      fun ω hω => by rwa [← sdiff_eq, sdiff_eq_empty] at hω
  have hfin : ∀ᵐ ω ∂P, ∀ n, (X n ω).Finite := ae_all_iff.2 fun n =>
    ((hX n).ae_finite_inter MeasurableSet.univ (hf.poissonIntensity_lt_top hUb n univ)).mono
      fun ω hω => by rwa [inter_univ] at hω
  filter_upwards [h31 g hg0 hgloc Ω P Y hY, hsub, hfin] with ω h31ω hsubω hfinω
  have hpt : ∀ (n : ℕ) (x : Plane), height φ (X n ω) x ≤ longestChain (Y n ω ∩ B') := fun n x =>
    calc height φ (X n ω) x ≤ qndsDepth (φ.flatCone p) (X n ω) x := h41 φ _ (hfinω n) p hp x
      _ ≤ qLongestChain (φ.flatCone p) (X n ω) := hD φ p hp _ x
      _ = longestChain (L '' X n ω) := hC φ p hp _
      _ = longestChain (Y n ω ∩ B') := by rw [inter_eq_left.2 ((image_mono (hsubω n)).trans hUB')]
  have hev : ∀ᶠ n : ℕ in atTop,
      (longestChain (Y n ω ∩ B') : ℝ≥0∞) / (n : ℝ≥0∞) ^ (1 / 2 : ℝ) < K + 1 :=
    eventually_lt_of_limsup_lt ((h31ω B' hB'rect).1.trans_lt (ENNReal.lt_add_right hKtop one_ne_zero))
  refine limsup_le_of_le (by isBoundedDefault) ?_
  filter_upwards [hev, eventually_ge_atTop 1] with n hn hn1
  refine iSup_le fun x => EReal.coe_le_coe_iff.2 ?_
  exact rpow_neg_half_mul_toNat_le (hpt n x) hn1 hK1 hn

end ParetoPeeling
