import ParetoPeeling.Steps.Sec4.Prop43Conditional
import ParetoPeeling.Steps.Sec4.Prop43
import ParetoPeeling.Steps.Sec4.Prop44
import ParetoPeeling.Proofs.Sec1.Thm11
import ParetoPeeling.Proofs.Sec3.NDSConsistency
import ParetoPeeling.Proofs.Sec6.ConeReduction
import ParetoPeeling.Proofs.Sec6.ConditionalSupersolution
import ParetoPeeling.Proofs.Sec7.PlanarGrowth
import ParetoPeeling.Proofs.Sec7.DualTwo
import ParetoPeeling.Proofs.Sec7.Nonzero
import ParetoPeeling.Proofs.Sec7.ReducedGrowth
import Mathlib.Analysis.Convex.Quasiconvex

/-!
# Proposition 4.3 and Theorem 1.1 under a backward-cone drop of `u^*`: proofs

Proofs of the conditional statements of `ParetoPeeling.Steps.Sec4.Prop43Conditional`:

* `prop43Conditional`: `Prop43ConditionalStmt`, from the literature input `LongestChainBoxInput` (through
  Proposition 3.2, `prop32`, applied to the image processes `L_{Q_p}(X_{nf})`, `p ∈ 𝒩*`).
* `thm11Conditional`: `Thm11ConditionalStmt`, from the same input, by the printed route (Lemma 4.2, Lemma 4.3
  corrected, Proposition 4.4, Lemma 4.4).
* `backwardConeDrop_of_quasiconcaveOn`, `hasBackwardConeDrops_of_quasiconcaveOn`: the drop hypothesis is satisfiable;
  it holds for every quasi-concave `u` on `ℝ²`, so `Thm11ConditionalStmt`
  applies whenever `u^*` is almost surely quasi-concave.

**The argument** (with the localization supplied
by the drop hypothesis). Fix `x₀`, `ψ` touching `u^*` from above at `x₀`, `p ∈ 𝒩*` with `α = ⟨Dψ(x₀), v_p⟩ > 0`,
`β = ⟨Dψ(x₀), w_p⟩ > 0`, and write `m = u^*(x₀)`, `L = L_{Q_p}`. For `η > 0` and `L_n = ⌈√n (m - η)⌉`, eq.
`eq:nds-upper-bound` (`height_le_add_qndsDepth`, localized: `height_le_add_longestChain`) gives
`u_n(y) ≤ L_n + ℓ(L(A_n ∩ (y - Q_p)))`, `A_n` the points of `X_{nf}` of height `≥ L_n`, so with `ū_n ≥ m - η` there.
1. *Localization by the drop.* `u^* < m - γ` on the compact piece `(x₀ - Q_p) ∩ {r₁/2 ≤ |z - x₀| ≤ R}` (drop and
   upper semicontinuity), hence `ū_n < m - η` near it for large `n` (`exists_thickening_eventually_lt`): the points
   of `A_n ∩ (y - Q_p)` lie in `B(x₀, r₁)` for `y` near `x₀`. This replaces "`u^* ≤ ψ` on `-Q_p`".
2. *Localization by the test function.* In `B(x₀, r₁)`, `ū_n < ψ + η'` for large `n` and
   `ψ(z) ≤ m + ⟨Dψ(x₀), z - x₀⟩ + θ |z - x₀|`, whence `⟨Dψ(x₀), x₀ - z⟩ ≤ η (1 + τ/2)` (`inner_le_of_taylor`): the
   points lie in a simplex `x' + S_{v'}` of depth `h = η (1 + τ)` in the coordinates of `L` (`mem_simplex`).
3. *Proposition 3.2* (`prop32`) for the image process bounds `limsup n^{-1/2} ℓ` there by
   `h (|w_p × v_p| F / (αβ))^{1/2}` (`simplex_bound_le`), `F > f(x₀)`; the half-relaxed limit at `x₀`
   gives `η ≤ h (|w_p × v_p| F/(αβ))^{1/2} + τη/4` (`one_le_of_backwardConeDrop`), hence
   `αβ ≤ |w_p × v_p| f(x₀)` (`mul_le_cross_mul_of_backwardConeDrop`), the claim.
-/

open MeasureTheory Filter Set Topology
open scoped InnerProductSpace ENNReal Pointwise

namespace ParetoPeeling

universe u

namespace Prop43Conditional

/-! ## Half-relaxed limits -/

/-- **Uniform upper bound near a compact set** (eq. `eq:upper-half-relaxed`): if `u^* < g` on a compact
`K` for a continuous `g`, then for some `ρ > 0` and all large `n`, `u_n < g` on the `ρ`-neighbourhood of `K`. -/
lemma exists_thickening_eventually_lt {u : ℕ → Plane → ℝ} {K : Set Plane} (hK : IsCompact K) {g : Plane → ℝ}
    (hg : Continuous g) (h : ∀ z ∈ K, upperHalfRelaxedLimit u z < (g z : EReal)) :
    ∃ ρ > 0, ∀ᶠ n : ℕ in atTop, ∀ y ∈ Metric.thickening ρ K, u n y < g y := by
  have hs : ∀ y ∈ K, {q : ℕ × Plane | u q.1 q.2 < g q.2} ∈ (atTop : Filter ℕ) ×ˢ 𝓝 y := by
    intro y hy
    obtain ⟨c, hc1, hc2⟩ := EReal.lt_iff_exists_real_btwn.1 (h y hy)
    obtain ⟨δ, hδ, hlt⟩ := exists_relaxedSup_lt hc1
    have hgc : ∀ᶠ z in 𝓝 y, c < g z := (hg.tendsto y).eventually (lt_mem_nhds (EReal.coe_lt_coe_iff.1 hc2))
    refine Filter.mem_of_superset (Filter.prod_mem_prod (eventually_one_le_and_inv_le (half_pos hδ))
      (Filter.inter_mem (Metric.ball_mem_nhds y (half_pos hδ)) hgc)) ?_
    rintro ⟨n, z⟩ ⟨⟨hn, hinv⟩, hz, hgz⟩
    have hz' : ‖z - y‖ < δ / 2 := by rwa [Metric.mem_ball, dist_eq_norm] at hz
    have h1 := (coe_le_relaxedSup (u := u) hn (x := y) (y := z) (δ := δ) (by linarith)).trans_lt hlt
    exact lt_trans (EReal.coe_lt_coe_iff.1 h1) hgz
  obtain ⟨t₁, ht₁, t₂, ht₂, hsub⟩ := Filter.mem_prod_iff.1 (hK.mem_prod_nhdsSet_of_forall hs)
  obtain ⟨ρ, hρ, hρt⟩ := (Metric.hasBasis_nhdsSet_thickening hK).mem_iff.1 ht₂
  refine ⟨ρ, hρ, ?_⟩
  filter_upwards [ht₁] with n hn y hy
  exact hsub (show (n, y) ∈ t₁ ×ˢ t₂ from ⟨hn, hρt hy⟩)

/-- If `u_n ≤ C` on `B(x₀, δ)` for all large `n`, then `u^*(x₀) ≤ C` (eq. `eq:upper-half-relaxed`). -/
lemma upperHalfRelaxedLimit_le_of_eventually_le {u : ℕ → Plane → ℝ} {x₀ : Plane} {δ C : ℝ} (hδ : 0 < δ)
    (h : ∀ᶠ n : ℕ in atTop, ∀ y ∈ Metric.closedBall x₀ δ, u n y ≤ C) :
    upperHalfRelaxedLimit u x₀ ≤ (C : EReal) := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 h
  have hpos : (0 : ℝ) < min δ ((N : ℝ) + 1)⁻¹ := lt_min hδ (by positivity)
  refine (upperHalfRelaxedLimit_le_relaxedSup hpos).trans (iSup₂_le fun n hn => iSup₂_le fun y hy => ?_)
  have h0 : 0 ≤ ‖y - x₀‖ := norm_nonneg _
  have h0' : 0 ≤ (n : ℝ)⁻¹ := inv_nonneg.2 (Nat.cast_nonneg n)
  have hinv : (n : ℝ)⁻¹ ≤ ((N : ℝ) + 1)⁻¹ := by linarith [min_le_right δ ((N : ℝ) + 1)⁻¹]
  have hy' : ‖y - x₀‖ ≤ δ := by linarith [min_le_left δ ((N : ℝ) + 1)⁻¹]
  have hNn := succ_le_of_inv_le hn hinv
  exact EReal.coe_le_coe_iff.2 (hN n (by omega) y (by rw [Metric.mem_closedBall, dist_eq_norm]; exact hy'))

/-! ## Heights and chains -/

/-- A point in the interior of the `L`-th peel `E_L(A)` has height at least `L` (eq. `eq:height`). -/
lemma coe_le_height_of_mem_interior_peel {φ : PlanarNorm} {A : Set Plane} {L : ℕ} {z : Plane}
    (hz : z ∈ interior (peel φ A L)) : (L : ℕ∞) ≤ height φ A z := by
  unfold height
  have hsub : (Set.Icc 1 L : Set ℕ) ⊆ {k : ℕ | 1 ≤ k ∧ z ∈ interior (peel φ A k)} :=
    fun k hk => ⟨hk.1, interior_mono (peel_antitone φ A hk.2) hz⟩
  calc (L : ℕ∞) = (Set.Icc 1 L).encard := by
        rw [← Finset.coe_Icc, Set.encard_coe_eq_coe_finsetCard, Nat.card_Icc]; simp
    _ ≤ _ := Set.encard_le_encard hsub

/-- **eq. `eq:q-longest-chain`, localized** (`s^Q_A(x) = ℓ^Q((x - Q) ∩ A)`): for `p ∈ 𝒩*`, the
depth of `Q_p`-nondominated sorting at `x` is at most the longest `Q_p`-chain of `A ∩ (x - Q_p)`. -/
lemma qndsDepth_le_qLongestChain_inter {φ : PlanarNorm} {p : Plane} (hp : p ∈ φ.cornerSet) (A : Set Plane)
    (x : Plane) :
    qndsDepth (φ.flatCone p) A x ≤ qLongestChain (φ.flatCone p) (A ∩ {c | ConeLE (φ.flatCone p) c x}) := by
  refine encard_le_of_forall_le fun n hn => ⟨hn.1, ?_⟩
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hn.1
  obtain ⟨C, hCA, hCc, hCcard, hCle⟩ := exists_isChain_of_mem_qndsHull
    (fun _ hx _ hy => add_mem_flatCone hx hy) (fun _ ht => smul_flatW_mem_flatCone hp ht) j x
    (interior_subset hn.2)
  have hsub : C ⊆ A ∩ {c | ConeLE (φ.flatCone p) c x} := fun c hc => ⟨hCA hc, hCle c hc⟩
  calc ((j + 1 : ℕ) : ℕ∞) = C.encard := by rw [hCcard]; push_cast; rfl
    _ ≤ _ := le_iSup_of_le C (le_iSup_of_le hsub
      (le_iSup_of_le (f := fun _ : IsChain (ConeLE (φ.flatCone p)) C => C.encard) hCc le_rfl))

/-- **eq. `eq:nds-upper-bound`** in the coordinates of `L_{Q_p}`: for finite `A`, `p ∈ 𝒩*`,
`L ∈ ℕ` and `y`, `u_A(y) ≤ L + ℓ(L_{Q_p}(A_L ∩ (y - Q_p)))` with `A_L = A ∩ int(E_L(A))`. -/
lemma height_le_add_longestChain {φ : PlanarNorm} {A : Set Plane} (hA : A.Finite) {p : Plane}
    (hp : p ∈ φ.cornerSet) (L : ℕ) (y : Plane) :
    height φ A y ≤ L + longestChain (qLinearMap (φ.flatW p) (φ.flatV p) ''
      (A ∩ interior (peel φ A L) ∩ {c | ConeLE (φ.flatCone p) c y})) := by
  refine (height_le_add_qndsDepth hA hp L y).trans ?_
  rw [← lemma42ChainChangeOfVariablesStep_holds φ p hp
    (A ∩ interior (peel φ A L) ∩ {c | ConeLE (φ.flatCone p) c y})]
  gcongr
  exact qndsDepth_le_qLongestChain_inter hp _ y

/-- `ℓ(A) ≤ #A`. -/
lemma longestChain_le_encard (A : Set Plane) : longestChain A ≤ A.encard :=
  iSup_le fun _ => iSup_le fun hC => iSup_le fun _ => Set.encard_le_encard hC

/-! ## Calculus and the effective Hamiltonian -/

/-- First-order Taylor bound at a point of differentiability:
`ψ(z) ≤ ψ(x₀) + ⟨Dψ(x₀), z - x₀⟩ + θ |z - x₀|` near `x₀`. -/
lemma exists_le_add_inner_add_mul_norm {ψ : Plane → ℝ} {x₀ : Plane} (hψ : DifferentiableAt ℝ ψ x₀) {θ : ℝ}
    (hθ : 0 < θ) : ∃ r > 0, ∀ z ∈ Metric.closedBall x₀ r,
      ψ z ≤ ψ x₀ + ⟪gradient ψ x₀, z - x₀⟫_ℝ + θ * ‖z - x₀‖ := by
  have h := hψ.hasGradientAt.hasFDerivAt.isLittleO.def hθ
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 h
  refine ⟨r / 2, half_pos hr, fun z hz => ?_⟩
  have h1 := hball z (Metric.closedBall_subset_ball (half_lt_self hr) hz)
  rw [InnerProductSpace.toDual_apply_apply, Real.norm_eq_abs] at h1
  have h2 := le_abs_self (ψ z - ψ x₀ - ⟪gradient ψ x₀, z - x₀⟫_ℝ)
  linarith

/-- If `0 ≤ c` and every term `⟨ξ, v_p⟩⟨ξ, w_p⟩/|v_p × w_p|`, `p ∈ 𝒩*`, is at most `c`, then `H̄_φ(ξ) ≤ c`
(eq. `eq:effective-hamiltonian`). -/
lemma effHamiltonian_le_of_forall {φ : PlanarNorm} {ξ : Plane} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ p ∈ φ.cornerSet, ⟪ξ, φ.flatV p⟫_ℝ * ⟪ξ, φ.flatW p⟫_ℝ / |cross (φ.flatV p) (φ.flatW p)| ≤ c) :
    φ.effHamiltonian ξ ≤ c := by
  have hE : φ.effHamiltonianE ξ ≤ (c : EReal) := by
    unfold PlanarNorm.effHamiltonianE
    exact max_le (iSup₂_le fun p hp => EReal.coe_le_coe_iff.2 (h p hp)) (EReal.coe_nonneg.2 hc)
  have h0 : (0 : EReal) ≤ φ.effHamiltonianE ξ := by
    unfold PlanarNorm.effHamiltonianE
    exact le_max_right _ _
  have := EReal.toReal_le_toReal hE (ne_bot_of_le_ne_bot EReal.zero_ne_bot h0) (EReal.coe_ne_top c)
  rw [EReal.toReal_coe] at this
  exact this

/-! ## Coordinates in the basis `{w, v}` -/

/-- The closed convex cone `{a w + b v | a, b ≥ 0}` (for `(w, v) = (w_p, v_p)` it is `Q_p`,
`isExtremalPair_flatCone`). -/
def wvCone (w v : Plane) : Set Plane := {x | ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ x = a • w + b • v}

section Coordinates

variable {w v : Plane}

lemma qLinearMap_sub (hc : cross w v ≠ 0) (a b : Plane) :
    qLinearMap w v (a - b) = qLinearMap w v a - qLinearMap w v b := by
  rw [← coe_qLinearEquiv_symm hc]
  exact map_sub _ a b

lemma eq_qLinearMap_smul_add (hc : cross w v ≠ 0) (e : Plane) :
    e = (qLinearMap w v e) 0 • w + (qLinearMap w v e) 1 • v := by
  have h := (qLinearEquiv hc).apply_symm_apply e
  rw [coe_qLinearEquiv_symm, qLinearEquiv_apply] at h
  exact h.symm

lemma inner_eq_qLinearMap (hc : cross w v ≠ 0) (ξ e : Plane) :
    ⟪ξ, e⟫_ℝ = (qLinearMap w v e) 0 * ⟪ξ, w⟫_ℝ + (qLinearMap w v e) 1 * ⟪ξ, v⟫_ℝ := by
  conv_lhs => rw [eq_qLinearMap_smul_add hc e]
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]

lemma norm_le_abs_qLinearMap (hc : cross w v ≠ 0) (hw : ‖w‖ = 1) (hv : ‖v‖ = 1) (e : Plane) :
    ‖e‖ ≤ |(qLinearMap w v e) 0| + |(qLinearMap w v e) 1| := by
  conv_lhs => rw [eq_qLinearMap_smul_add hc e]
  refine (norm_add_le _ _).trans (le_of_eq ?_)
  rw [norm_smul, norm_smul, hw, hv, Real.norm_eq_abs, Real.norm_eq_abs, mul_one, mul_one]

lemma mem_wvCone_iff (hc : cross w v ≠ 0) (q : Plane) :
    q ∈ wvCone w v ↔ 0 ≤ (qLinearMap w v q) 0 ∧ 0 ≤ (qLinearMap w v q) 1 := by
  constructor
  · rintro ⟨a, b, ha, hb, rfl⟩
    rw [qLinearMap_smul_add_smul hc]
    exact ⟨ha, hb⟩
  · rintro ⟨h0, h1⟩
    exact ⟨_, _, h0, h1, eq_qLinearMap_smul_add hc q⟩

lemma isClosed_wvCone (hc : cross w v ≠ 0) : IsClosed (wvCone w v) := by
  have h0 : Continuous fun q : Plane => (qLinearMap w v q) 0 :=
    (EuclideanSpace.proj (0 : Fin 2)).continuous.comp (continuous_qLinearMap hc)
  have h1 : Continuous fun q : Plane => (qLinearMap w v q) 1 :=
    (EuclideanSpace.proj (1 : Fin 2)).continuous.comp (continuous_qLinearMap hc)
  have : wvCone w v = {q | 0 ≤ (qLinearMap w v q) 0} ∩ {q | 0 ≤ (qLinearMap w v q) 1} := by
    ext q
    exact mem_wvCone_iff hc q
  rw [this]
  exact (isClosed_le continuous_const h0).inter (isClosed_le continuous_const h1)

/-- For `q ∈ Q = {aw + bv}` and `μ = min(⟨ξ, v⟩, ⟨ξ, w⟩) ≥ 0`, `μ |q| ≤ ⟨ξ, q⟩` (`ψ` increases along `Q_p`).
-/
lemma min_mul_norm_le_inner (hc : cross w v ≠ 0) (hw : ‖w‖ = 1) (hv : ‖v‖ = 1) {ξ q : Plane}
    (hμ : 0 ≤ min ⟪ξ, v⟫_ℝ ⟪ξ, w⟫_ℝ) (hq : q ∈ wvCone w v) :
    min ⟪ξ, v⟫_ℝ ⟪ξ, w⟫_ℝ * ‖q‖ ≤ ⟪ξ, q⟫_ℝ := by
  obtain ⟨h0, h1⟩ := (mem_wvCone_iff hc q).1 hq
  have hn := norm_le_abs_qLinearMap hc hw hv q
  rw [abs_of_nonneg h0, abs_of_nonneg h1] at hn
  rw [inner_eq_qLinearMap hc ξ q]
  have e1 := mul_le_mul_of_nonneg_left hn hμ
  have e2 := mul_le_mul_of_nonneg_left (min_le_right ⟪ξ, v⟫_ℝ ⟪ξ, w⟫_ℝ) h0
  have e3 := mul_le_mul_of_nonneg_left (min_le_left ⟪ξ, v⟫_ℝ ⟪ξ, w⟫_ℝ) h1
  nlinarith

lemma inner_pt (d : Plane) (a b : ℝ) : ⟪d, pt a b⟫_ℝ = d 0 * a + d 1 * b := by
  simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]

/-- **The simplex `S_q`** in the coordinates of `L = L_Q`: if `y - z ∈ Q`, `L(y - x₀) ≤ (κ, κ)` and
`⟨ξ, x₀ - z⟩ + κ (⟨ξ, v⟩ + ⟨ξ, w⟩) ≤ h`, then `L(z) ∈ L(x₀) + (κ, κ) + S_{v'}`,
`v' = (⟨ξ, w⟩/h, ⟨ξ, v⟩/h)`. -/
lemma mem_simplex (hc : cross w v ≠ 0) {ξ x₀ y z : Plane} {κ h : ℝ} (hh : 0 < h) (hq : y - z ∈ wvCone w v)
    (hy0 : (qLinearMap w v (y - x₀)) 0 ≤ κ) (hy1 : (qLinearMap w v (y - x₀)) 1 ≤ κ)
    (hI : ⟪ξ, x₀ - z⟫_ℝ + κ * (⟪ξ, v⟫_ℝ + ⟪ξ, w⟫_ℝ) ≤ h) :
    qLinearMap w v z ∈ (qLinearMap w v x₀ + pt κ κ) +ᵥ ndsSimplex (pt (⟪ξ, w⟫_ℝ / h) (⟪ξ, v⟫_ℝ / h)) := by
  obtain ⟨hq0, hq1⟩ := (mem_wvCone_iff hc _).1 hq
  have hz : qLinearMap w v z =
      qLinearMap w v x₀ + qLinearMap w v (y - x₀) - qLinearMap w v (y - z) := by
    rw [qLinearMap_sub hc, qLinearMap_sub hc]
    abel
  rw [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add]
  have hd0 : (-(qLinearMap w v x₀ + pt κ κ) + qLinearMap w v z) 0 =
      (qLinearMap w v (y - x₀)) 0 - (qLinearMap w v (y - z)) 0 - κ := by
    rw [hz]
    simp only [PiLp.add_apply, PiLp.neg_apply, PiLp.sub_apply, pt_zero]
    ring
  have hd1 : (-(qLinearMap w v x₀ + pt κ κ) + qLinearMap w v z) 1 =
      (qLinearMap w v (y - x₀)) 1 - (qLinearMap w v (y - z)) 1 - κ := by
    rw [hz]
    simp only [PiLp.add_apply, PiLp.neg_apply, PiLp.sub_apply, pt_one]
    ring
  have e1 := inner_eq_qLinearMap hc ξ (y - x₀)
  have e2 := inner_eq_qLinearMap hc ξ (y - z)
  have e3 : ⟪ξ, x₀ - z⟫_ℝ = ⟪ξ, y - z⟫_ℝ - ⟪ξ, y - x₀⟫_ℝ := by
    rw [← inner_sub_right]
    congr 1
    abel
  simp only [ndsSimplex, Set.mem_setOf_eq]
  refine ⟨by rw [hd0]; linarith, by rw [hd1]; linarith, ?_⟩
  rw [inner_pt, hd0, hd1]
  have hsum : ((qLinearMap w v (y - x₀)) 0 - (qLinearMap w v (y - z)) 0 - κ) * (⟪ξ, w⟫_ℝ / h) +
      ((qLinearMap w v (y - x₀)) 1 - (qLinearMap w v (y - z)) 1 - κ) * (⟪ξ, v⟫_ℝ / h) =
      (-⟪ξ, x₀ - z⟫_ℝ - κ * (⟪ξ, v⟫_ℝ + ⟪ξ, w⟫_ℝ)) / h := by
    rw [e3, e1, e2]
    field_simp
    ring
  rw [hsum]
  have : -1 ≤ (-⟪ξ, x₀ - z⟫_ℝ - κ * (⟪ξ, v⟫_ℝ + ⟪ξ, w⟫_ℝ)) / h := by
    rw [le_div_iff₀ hh]
    linarith
  linarith

/-- The points of the simplex `L(x₀) + (κ, κ) + S_{v'}`, `v' = (b/h, a/h)` with `a, b > 0`, are mapped by
`L^{-1}` into `B(x₀, 2κ + h/b + h/a)` (the simplex shrinks to `x₀`). -/
lemma norm_sub_le_of_mem_simplex (hc : cross w v ≠ 0) (hw : ‖w‖ = 1) (hv : ‖v‖ = 1) {x₀ y : Plane}
    {a b κ h : ℝ} (ha : 0 < a) (hb : 0 < b) (hh : 0 < h) (hκ : 0 ≤ κ)
    (hy : y ∈ (qLinearMap w v x₀ + pt κ κ) +ᵥ ndsSimplex (pt (b / h) (a / h))) :
    ‖(y 0 • w + y 1 • v) - x₀‖ ≤ 2 * κ + h / b + h / a := by
  rw [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add] at hy
  obtain ⟨hd0, hd1, hd2⟩ := hy
  rw [inner_pt] at hd2
  set d := -(qLinearMap w v x₀ + pt κ κ) + y with hd
  have hy0 : y 0 = (qLinearMap w v x₀) 0 + κ + d 0 := by
    rw [hd]; simp only [PiLp.add_apply, PiLp.neg_apply, pt_zero]; ring
  have hy1 : y 1 = (qLinearMap w v x₀) 1 + κ + d 1 := by
    rw [hd]; simp only [PiLp.add_apply, PiLp.neg_apply, pt_one]; ring
  have hx0 := eq_qLinearMap_smul_add hc x₀
  have hx : (y 0 • w + y 1 • v) - x₀ = (κ + d 0) • w + (κ + d 1) • v := by
    calc (y 0 • w + y 1 • v) - x₀ =
        (y 0 • w + y 1 • v) - ((qLinearMap w v x₀) 0 • w + (qLinearMap w v x₀) 1 • v) := by rw [← hx0]
      _ = (κ + d 0) • w + (κ + d 1) • v := by
        rw [hy0, hy1]
        simp only [add_smul]
        abel
  rw [hx]
  have hn : ‖(κ + d 0) • w + (κ + d 1) • v‖ ≤ |κ + d 0| + |κ + d 1| := by
    refine (norm_add_le _ _).trans (le_of_eq ?_)
    rw [norm_smul, norm_smul, hw, hv, Real.norm_eq_abs, Real.norm_eq_abs, mul_one, mul_one]
  have hab0 : |κ + d 0| ≤ κ - d 0 := by
    rw [abs_le]; constructor <;> linarith
  have hab1 : |κ + d 1| ≤ κ - d 1 := by
    rw [abs_le]; constructor <;> linarith
  have hneg1 : d 1 * (a / h) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hd1 (div_pos ha hh).le
  have hneg0 : d 0 * (b / h) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hd0 (div_pos hb hh).le
  have h0 : -d 0 ≤ h / b := by
    rw [le_div_iff₀ hb]
    have : -1 ≤ d 0 * b / h := by
      have : d 0 * (b / h) = d 0 * b / h := by ring
      linarith
    rw [le_div_iff₀ hh] at this
    linarith
  have h1 : -d 1 ≤ h / a := by
    rw [le_div_iff₀ ha]
    have : -1 ≤ d 1 * a / h := by
      have : d 1 * (a / h) = d 1 * a / h := by ring
      linarith
    rw [le_div_iff₀ hh] at this
    linarith
  linarith

end Coordinates

/-! ## Arithmetic -/

/-- The self-improving bound of the localization by the test function: with `I = ⟨ξ, x₀ - z⟩ = a + I'`,
`a = ⟨ξ, q⟩ ≥ μ |q|`, `I' = ⟨ξ, x₀ - y⟩ ≥ -|ξ| d`, `|z - x₀| ≤ |q| + d` and the Taylor bound
`I < η + η' + θ |z - x₀|`, a small `θ` gives `I ≤ η (1 + τ/2)`. -/
lemma inner_le_of_taylor {a Nq d nz I I' η η' θ μ τ N : ℝ} (hμ : 0 < μ) (hθ : 0 ≤ θ) (hθμ : θ ≤ μ / 2)
    (hθD : θ * (4 + μ + 2 * N + μ) ≤ μ * τ / 4) (hN : 0 ≤ N) (hNq : 0 ≤ Nq) (hd : 0 ≤ d) (hdη : d ≤ η)
    (hη'η : η' ≤ η) (hη' : η' = τ * η / 4) (ha : μ * Nq ≤ a) (hI' : -(N * d) ≤ I') (hI : I = a + I')
    (hnz : nz ≤ Nq + d) (hT : I < η + η' + θ * nz) : I ≤ η * (1 + τ / 2) := by
  have h1 : θ * nz ≤ θ * (Nq + d) := mul_le_mul_of_nonneg_left hnz hθ
  have h2 : θ * Nq ≤ μ / 2 * Nq := mul_le_mul_of_nonneg_right hθμ hNq
  have h3 : θ * d ≤ μ / 2 * d := mul_le_mul_of_nonneg_right hθμ hd
  have h4 : (μ / 2 + N) * d ≤ (μ / 2 + N) * η := mul_le_mul_of_nonneg_left hdη (by linarith)
  have h5 : μ * Nq ≤ η * (4 + μ + 2 * N) := by linarith
  have h6 : μ * d ≤ μ * η := mul_le_mul_of_nonneg_left hdη hμ.le
  have h7 : μ * (θ * (Nq + d)) ≤ θ * (η * (4 + μ + 2 * N) + μ * η) := by
    have e : μ * (θ * (Nq + d)) = θ * (μ * Nq + μ * d) := by ring
    rw [e]
    exact mul_le_mul_of_nonneg_left (by linarith) hθ
  have hη : 0 ≤ η := hd.trans hdη
  have h9 : η * (θ * (4 + μ + 2 * N + μ)) ≤ η * (μ * τ / 4) := mul_le_mul_of_nonneg_left hθD hη
  have h10 : θ * (Nq + d) ≤ τ * η / 4 := by
    have e : μ * (θ * (Nq + d)) ≤ μ * (τ * η / 4) := by linarith
    exact le_of_mul_le_mul_left e hμ
  linarith

/-- The bound of Proposition 3.2 on a simplex of depth `h` (eq. `eq:simplex-change-of-variables`): if
`g ≤ M` on `S`, then `((sup_S g)/(v'₁ v'₂))^{1/2} ≤ (M/(ab))^{1/2} h` for `v' = (b/h, a/h)`. -/
lemma simplex_bound_le {g : Plane → ℝ} {S : Set Plane} {M a b h : ℝ} (hM : 0 ≤ M) (ha : 0 < a) (hb : 0 < b)
    (hh : 0 < h) (hg : ∀ y ∈ S, g y ≤ M) :
    ((⨆ y ∈ S, ENNReal.ofReal (g y)) / ENNReal.ofReal (b / h * (a / h))) ^ (1 / 2 : ℝ) ≤
      ENNReal.ofReal (Real.sqrt (M / (a * b)) * h) := by
  have h1 : (⨆ y ∈ S, ENNReal.ofReal (g y)) ≤ ENNReal.ofReal M :=
    iSup₂_le fun y hy => ENNReal.ofReal_le_ofReal (hg y hy)
  have hpos : 0 < b / h * (a / h) := mul_pos (div_pos hb hh) (div_pos ha hh)
  have ha' := ha.ne'
  have hb' := hb.ne'
  have hh' := hh.ne'
  calc ((⨆ y ∈ S, ENNReal.ofReal (g y)) / ENNReal.ofReal (b / h * (a / h))) ^ (1 / 2 : ℝ)
      ≤ (ENNReal.ofReal M / ENNReal.ofReal (b / h * (a / h))) ^ (1 / 2 : ℝ) :=
        ENNReal.rpow_le_rpow (ENNReal.div_le_div_right h1 _) (by norm_num)
    _ = ENNReal.ofReal ((M / (b / h * (a / h))) ^ (1 / 2 : ℝ)) := by
        rw [← ENNReal.ofReal_div_of_pos hpos,
          ENNReal.ofReal_rpow_of_nonneg (div_nonneg hM hpos.le) (by norm_num)]
    _ = ENNReal.ofReal (Real.sqrt (M / (a * b)) * h) := by
        congr 1
        rw [← Real.sqrt_eq_rpow, show M / (b / h * (a / h)) = M / (a * b) * h ^ 2 by field_simp,
          Real.sqrt_mul (div_nonneg hM (mul_pos ha hb).le), Real.sqrt_sq hh.le]

/-! ## The pathwise argument -/

/-- **Pathwise core of the conditional Proposition 4.3** (with the localization
supplied by the drop): for finite `A_n ⊆ U`, `ū_n = n^{-1/2} u_{A_n}`, a basis `(w, v)` of unit vectors with
`w × v > 0`, the bound of eq. `eq:nds-upper-bound` in the coordinates `L = L_{(w,v)}` (`hDPP`), the bound of
Proposition 3.2 for `L(A_n)` (`hchain`, with an intensity `g = (w × v) f ∘ L^{-1}` on `L(U)`), a test function `ψ`
touching `u^*` from above at `x₀ ∈ U` with `α = ⟨Dψ(x₀), v⟩ > 0`, `β = ⟨Dψ(x₀), w⟩ > 0`, and the drop of `u^*` along
`x₀ - {aw + bv}`: for every `F > f(x₀)` and `τ ∈ (0, 1)`, `1 ≤ (1 + τ) ((w × v) F/(αβ))^{1/2} + τ/4`. -/
theorem one_le_of_backwardConeDrop {φ : PlanarNorm} {U : Set Plane} {f : Plane → ℝ} (hU : IsOpen U)
    (hUb : Bornology.IsBounded U) (hf : IsAdmissibleDensity U f) {A : ℕ → Set Plane}
    (hfin : ∀ n, (A n).Finite) (hAU : ∀ n, A n ⊆ U) {u : ℕ → Plane → ℝ}
    (hu : ∀ n y, u n y = (n : ℝ) ^ (-(1 / 2 : ℝ)) * ((height φ (A n) y).toNat : ℝ))
    {w v : Plane} (hw1 : ‖w‖ = 1) (hv1 : ‖v‖ = 1) (hc : 0 < cross w v)
    (hDPP : ∀ (n L : ℕ) (y : Plane), height φ (A n) y ≤ L + longestChain (qLinearMap w v ''
      (A n ∩ interior (peel φ (A n) L) ∩ {z | y - z ∈ wvCone w v})))
    {g : Plane → ℝ}
    (hgval : ∀ z : Plane, z 0 • w + z 1 • v ∈ U → g z = cross w v * f (z 0 • w + z 1 • v))
    (hchain : ∀ v' : Plane, 0 < v' 0 → 0 < v' 1 → ∀ x' : Plane,
      limsup (fun n : ℕ => (longestChain ((x' +ᵥ ndsSimplex v') ∩ qLinearMap w v '' A n) : ℝ≥0∞) /
          (n : ℝ≥0∞) ^ (1 / 2 : ℝ)) atTop ≤
        ((⨆ y ∈ x' +ᵥ ndsSimplex v', ENNReal.ofReal (g y)) / ENNReal.ofReal (v' 0 * v' 1)) ^ (1 / 2 : ℝ))
    {x₀ : Plane} (hx₀ : x₀ ∈ U) {ψ : Plane → ℝ} (hψ : DifferentiableAt ℝ ψ x₀)
    (htouch : TouchesFromAboveEReal ψ (upperHalfRelaxedLimit u) x₀)
    (hα : 0 < ⟪gradient ψ x₀, v⟫_ℝ) (hβ : 0 < ⟪gradient ψ x₀, w⟫_ℝ)
    (hdrop : ∀ q ∈ wvCone w v, q ≠ 0 → upperHalfRelaxedLimit u (x₀ - q) < upperHalfRelaxedLimit u x₀)
    {F τ : ℝ} (hF : f x₀ < F) (hτ : 0 < τ) (hτ1 : τ < 1) :
    1 ≤ (1 + τ) * Real.sqrt (cross w v * F / (⟪gradient ψ x₀, v⟫_ℝ * ⟪gradient ψ x₀, w⟫_ℝ)) + τ / 4 := by
  have hc' : cross w v ≠ 0 := hc.ne'
  generalize hξ : gradient ψ x₀ = ξ at hα hβ ⊢
  obtain ⟨Rt, hRt, hle, hm⟩ := htouch
  -- `u^* ≥ 0` and `m = u^*(x₀) > 0`
  have hnn : ∀ z, (0 : EReal) ≤ upperHalfRelaxedLimit u z := fun z =>
    (le_lowerHalfRelaxedLimit_of_le (u := u) (a := 0) (fun n _ y => by
      rw [hu]
      exact EReal.coe_nonneg.2 (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _) (Nat.cast_nonneg _)))
      z).trans (lowerHalfRelaxedLimit_le_upperHalfRelaxedLimit u z)
  have hw0 : w ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hw1
    exact zero_ne_one hw1
  have hwQ : w ∈ wvCone w v := ⟨1, 0, zero_le_one, le_rfl, by simp⟩
  have hm0 : 0 < ψ x₀ := by
    have h1 := (hnn (x₀ - w)).trans_lt (hdrop w hwQ hw0)
    rw [← hm] at h1
    exact EReal.coe_pos.1 h1
  -- a ball around `x₀` in `U` where `f < F`
  obtain ⟨rF, hrF, hrFU, hrFf⟩ : ∃ r > 0, Metric.ball x₀ r ⊆ U ∧ ∀ z ∈ Metric.ball x₀ r, f z < F := by
    have h1 : ∀ᶠ z in 𝓝 x₀, f z < F :=
      Filter.Tendsto.eventually (hf.2.2.continuousAt (hU.mem_nhds hx₀)) (gt_mem_nhds hF)
    obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1
      (h1.and (Filter.eventually_of_mem (hU.mem_nhds hx₀) fun z hz => hz))
    exact ⟨r, hr, fun z hz => (hball z hz).2, fun z hz => (hball z hz).1⟩
  -- constants
  obtain ⟨μ, hμdef⟩ : ∃ μ, μ = min ⟪ξ, v⟫_ℝ ⟪ξ, w⟫_ℝ := ⟨_, rfl⟩
  have hμ : 0 < μ := by rw [hμdef]; exact lt_min hα hβ
  have hD : 0 < 4 + μ + 2 * ‖ξ‖ + μ := by have := norm_nonneg ξ; linarith
  obtain ⟨θ, hθdef⟩ : ∃ θ, θ = min (μ / 2) (μ * τ / (4 * (4 + μ + 2 * ‖ξ‖ + μ))) := ⟨_, rfl⟩
  have hθ : 0 < θ := by
    rw [hθdef]; exact lt_min (half_pos hμ) (div_pos (mul_pos hμ hτ) (by linarith))
  have hθμ : θ ≤ μ / 2 := by rw [hθdef]; exact min_le_left _ _
  have hθD : θ * (4 + μ + 2 * ‖ξ‖ + μ) ≤ μ * τ / 4 := by
    have h1 : θ ≤ μ * τ / (4 * (4 + μ + 2 * ‖ξ‖ + μ)) := by rw [hθdef]; exact min_le_right _ _
    have h2 := mul_le_mul_of_nonneg_right h1 hD.le
    rw [div_mul_eq_mul_div, mul_div_mul_right _ _ hD.ne'] at h2
    exact h2
  obtain ⟨rθ, hrθ, htay⟩ := exists_le_add_inner_add_mul_norm hψ hθ
  rw [hξ] at htay
  obtain ⟨r₁, hr₁def⟩ : ∃ r, r = min Rt rθ := ⟨_, rfl⟩
  have hr₁ : 0 < r₁ := by rw [hr₁def]; exact lt_min hRt hrθ
  have hr₁t : r₁ ≤ Rt := by rw [hr₁def]; exact min_le_left _ _
  have hr₁θ : r₁ ≤ rθ := by rw [hr₁def]; exact min_le_right _ _
  obtain ⟨R₀, hR₀⟩ := hUb.subset_closedBall x₀
  -- the compact piece of the backward cone and the drop gap `γ`
  obtain ⟨K₁, hK₁def⟩ : ∃ K : Set Plane,
      K = (fun q => x₀ - q) '' {q | q ∈ wvCone w v ∧ r₁ / 2 ≤ ‖q‖ ∧ ‖q‖ ≤ R₀ + 1} := ⟨_, rfl⟩
  have hK₁ : IsCompact K₁ := by
    rw [hK₁def]
    refine IsCompact.image ?_ (continuous_const.sub continuous_id)
    refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
    · exact (isClosed_wvCone hc').inter ((isClosed_le continuous_const continuous_norm).inter
        (isClosed_le continuous_norm continuous_const))
    · refine (Metric.isBounded_closedBall (x := (0 : Plane)) (r := R₀ + 1)).subset fun q hq => ?_
      rw [Metric.mem_closedBall, dist_zero_right]
      exact hq.2.2
  obtain ⟨γ, hγ, hgap⟩ : ∃ γ > 0, ∀ z ∈ K₁, upperHalfRelaxedLimit u z < ((ψ x₀ - γ : ℝ) : EReal) := by
    rcases K₁.eq_empty_or_nonempty with hK | hK
    · refine ⟨1, one_pos, fun z hz => ?_⟩
      rw [hK] at hz
      simp at hz
    · obtain ⟨z₁, hz₁, hmax⟩ :=
        ((upperSemicontinuous_upperHalfRelaxedLimit u).upperSemicontinuousOn K₁).exists_isMaxOn hK hK₁
      have hz₁' := hz₁
      rw [hK₁def] at hz₁'
      obtain ⟨q₁, ⟨hq₁Q, hq₁r, -⟩, rfl⟩ := hz₁'
      have hq₁0 : q₁ ≠ 0 := by
        intro h0
        rw [h0, norm_zero] at hq₁r
        linarith
      have hlt := hdrop q₁ hq₁Q hq₁0
      rw [← hm] at hlt
      obtain ⟨c₁, hc₁, hc₁m⟩ := EReal.lt_iff_exists_real_btwn.1 hlt
      refine ⟨ψ x₀ - c₁, by have := EReal.coe_lt_coe_iff.1 hc₁m; linarith, fun z hz => ?_⟩
      rw [sub_sub_cancel]
      exact (hmax hz).trans_lt hc₁
  obtain ⟨E, hEdef⟩ : ∃ E, E = τ / (⟪ξ, v⟫_ℝ + ⟪ξ, w⟫_ℝ) + (1 + τ) / ⟪ξ, w⟫_ℝ + (1 + τ) / ⟪ξ, v⟫_ℝ :=
    ⟨_, rfl⟩
  have hE : 0 < E := by
    rw [hEdef]
    have h1 : 0 < 1 + τ := by linarith
    exact add_pos (add_pos (div_pos hτ (add_pos hα hβ)) (div_pos h1 hβ)) (div_pos h1 hα)
  obtain ⟨η, hηdef⟩ : ∃ η, η = min (min γ (ψ x₀)) (rF / (2 * E)) := ⟨_, rfl⟩
  have hη : 0 < η := by
    rw [hηdef]; exact lt_min (lt_min hγ hm0) (div_pos hrF (mul_pos two_pos hE))
  have hηγ : η ≤ γ := by rw [hηdef]; exact (min_le_left _ _).trans (min_le_left _ _)
  have hηm : η ≤ ψ x₀ := by rw [hηdef]; exact (min_le_left _ _).trans (min_le_right _ _)
  have hηE : η * E ≤ rF / 2 := by
    have h1 : η ≤ rF / (2 * E) := by rw [hηdef]; exact min_le_right _ _
    have h2 := mul_le_mul_of_nonneg_right h1 hE.le
    rw [div_mul_eq_mul_div, mul_div_mul_right _ _ hE.ne'] at h2
    exact h2
  obtain ⟨η', hη'def⟩ : ∃ η', η' = τ * η / 4 := ⟨_, rfl⟩
  have hη'η : η' ≤ η := by
    rw [hη'def]
    have := mul_le_mul_of_nonneg_right hτ1.le hη.le
    linarith
  obtain ⟨κ, hκdef⟩ : ∃ κ, κ = τ * η / (2 * (⟪ξ, v⟫_ℝ + ⟪ξ, w⟫_ℝ)) := ⟨_, rfl⟩
  have hκ : 0 < κ := by
    rw [hκdef]; exact div_pos (mul_pos hτ hη) (mul_pos two_pos (add_pos hα hβ))
  have hκab : κ * (⟪ξ, v⟫_ℝ + ⟪ξ, w⟫_ℝ) = τ * η / 2 := by
    rw [hκdef, div_mul_eq_mul_div, mul_div_mul_right _ _ (add_pos hα hβ).ne']
  obtain ⟨h, hhdef⟩ : ∃ h, h = η * (1 + τ) := ⟨_, rfl⟩
  have hh : 0 < h := by rw [hhdef]; exact mul_pos hη (by linarith)
  obtain ⟨ε, hεdef⟩ : ∃ ε, ε = τ * η / 8 := ⟨_, rfl⟩
  have hε : 0 < ε := by rw [hεdef]; exact div_pos (mul_pos hτ hη) (by norm_num)
  obtain ⟨s, hsdef⟩ : ∃ s, s = Real.sqrt (cross w v * F / (⟪ξ, v⟫_ℝ * ⟪ξ, w⟫_ℝ)) := ⟨_, rfl⟩
  rw [← hsdef]
  have hs : 0 ≤ s := by rw [hsdef]; exact Real.sqrt_nonneg _
  -- (a) `ū_n < m - η` near the compact piece of the backward cone
  obtain ⟨ρ, hρ, hev1⟩ := exists_thickening_eventually_lt hK₁ (g := fun _ => ψ x₀ - η) continuous_const
    (fun z hz => (hgap z hz).trans_le (EReal.coe_le_coe_iff.2 (by linarith)))
  -- (b) `ū_n < ψ + η'` on `B(x₀, r₁)`, with the Taylor bound for `ψ`
  obtain ⟨ρ₂, hρ₂, hev2⟩ := exists_thickening_eventually_lt (isCompact_closedBall x₀ r₁)
    (g := fun z => ψ x₀ + ⟪ξ, z - x₀⟫_ℝ + θ * ‖z - x₀‖ + η')
    (((continuous_const.add (continuous_const.inner (continuous_id.sub continuous_const))).add
      (continuous_const.mul (continuous_id.sub continuous_const).norm)).add continuous_const)
    (fun z hz => by
      have h1 := hle z (Metric.closedBall_subset_closedBall hr₁t hz)
      have h2 := htay z (Metric.closedBall_subset_closedBall hr₁θ hz)
      refine h1.trans_lt (EReal.coe_lt_coe_iff.2 ?_)
      show ψ z < ψ x₀ + ⟪ξ, z - x₀⟫_ℝ + θ * ‖z - x₀‖ + η'
      have : 0 < η' := by rw [hη'def]; exact div_pos (mul_pos hτ hη) (by norm_num)
      linarith)
  -- (c) Proposition 3.2 on the simplex
  have hv'0 : 0 < (pt (⟪ξ, w⟫_ℝ / h) (⟪ξ, v⟫_ℝ / h)) 0 := by rw [pt_zero]; exact div_pos hβ hh
  have hv'1 : 0 < (pt (⟪ξ, w⟫_ℝ / h) (⟪ξ, v⟫_ℝ / h)) 1 := by rw [pt_one]; exact div_pos hα hh
  have hgS : ∀ y ∈ (qLinearMap w v x₀ + pt κ κ) +ᵥ ndsSimplex (pt (⟪ξ, w⟫_ℝ / h) (⟪ξ, v⟫_ℝ / h)),
      g y ≤ cross w v * F := by
    intro y hy
    have h1 := norm_sub_le_of_mem_simplex hc' hw1 hv1 hα hβ hh hκ.le hy
    have h2κ : 2 * κ = τ * η / (⟪ξ, v⟫_ℝ + ⟪ξ, w⟫_ℝ) := by
      rw [eq_div_iff (add_pos hα hβ).ne']
      linarith
    have e : 2 * κ + h / ⟪ξ, w⟫_ℝ + h / ⟪ξ, v⟫_ℝ = η * E := by
      rw [h2κ, hhdef, hEdef]
      ring
    have hmem : y 0 • w + y 1 • v ∈ Metric.ball x₀ rF := by
      rw [Metric.mem_ball, dist_eq_norm]
      linarith
    rw [hgval y (hrFU hmem)]
    exact mul_le_mul_of_nonneg_left (hrFf _ hmem).le hc.le
  have hF0 : 0 < F := (hf.2.1 x₀ hx₀).trans hF
  have hbound := (hchain _ hv'0 hv'1 (qLinearMap w v x₀ + pt κ κ)).trans
    (simplex_bound_le (mul_pos hc hF0).le hα hβ hh hgS)
  rw [← hsdef] at hbound
  have hsh : 0 < s * h + ε := by have := mul_nonneg hs hh.le; linarith
  have hev3 := Filter.eventually_lt_of_limsup_lt
    (hbound.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hsh).2 (by linarith)))
  -- (d) `n^{-1/2} < ε`
  have hev4 : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (-(1 / 2 : ℝ)) < ε := by
    have ht := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp tendsto_natCast_atTop_atTop
    filter_upwards [ht.eventually (gt_mem_nhds hε)] with n hn using hn
  -- `L(y - x₀)` is small for `y` near `x₀`
  obtain ⟨δL, hδL, hLy⟩ : ∃ δL > 0, ∀ y ∈ Metric.closedBall x₀ δL,
      |(qLinearMap w v (y - x₀)) 0| ≤ κ ∧ |(qLinearMap w v (y - x₀)) 1| ≤ κ := by
    have hcont : Continuous fun y => qLinearMap w v (y - x₀) :=
      (continuous_qLinearMap hc').comp (continuous_id.sub continuous_const)
    have h0 : (fun y => qLinearMap w v (y - x₀)) x₀ = 0 := by
      show qLinearMap w v (x₀ - x₀) = 0
      rw [sub_self, ← coe_qLinearEquiv_symm hc']
      exact map_zero _
    obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1
      ((hcont.tendsto' x₀ 0 h0).eventually_mem (Metric.ball_mem_nhds 0 hκ))
    refine ⟨r / 2, half_pos hr, fun y hy => ?_⟩
    have h1 := hball y (Metric.closedBall_subset_ball (half_lt_self hr) hy)
    rw [Metric.mem_ball, dist_zero_right] at h1
    exact ⟨(abs_apply_le_norm _ 0).trans h1.le, (abs_apply_le_norm _ 1).trans h1.le⟩
  obtain ⟨δ, hδdef⟩ : ∃ δ, δ = min (min η (ρ / 2)) (min (r₁ / 2) (min 1 δL)) := ⟨_, rfl⟩
  have hδ : 0 < δ := by
    rw [hδdef]
    exact lt_min (lt_min hη (half_pos hρ)) (lt_min (half_pos hr₁) (lt_min one_pos hδL))
  have hδη : δ ≤ η := by rw [hδdef]; exact (min_le_left _ _).trans (min_le_left _ _)
  have hδρ : δ ≤ ρ / 2 := by rw [hδdef]; exact (min_le_left _ _).trans (min_le_right _ _)
  have hδr : δ ≤ r₁ / 2 := by rw [hδdef]; exact (min_le_right _ _).trans (min_le_left _ _)
  have hδ1 : δ ≤ 1 := by
    rw [hδdef]; exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδL' : δ ≤ δL := by
    rw [hδdef]; exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  -- the eventual bound on `B(x₀, δ)`
  have hfinal : ∀ᶠ n : ℕ in atTop, ∀ y ∈ Metric.closedBall x₀ δ,
      u n y ≤ (ψ x₀ - η + ε) + (s * h + ε) := by
    filter_upwards [hev1, hev2, hev3, hev4, eventually_ge_atTop 1] with n h1 h2 h3 h4 h5 y hy
    have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 h5
    have hrn : (n : ℝ) ^ (-(1 / 2 : ℝ)) * (n : ℝ) ^ (1 / 2 : ℝ) = 1 := by
      rw [← Real.rpow_add hn0]; norm_num
    have hr0 : 0 ≤ (n : ℝ) ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hn0.le _
    have hsq0 : 0 ≤ (n : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_nonneg hn0.le _
    have hyx : ‖y - x₀‖ ≤ δ := by rw [← dist_eq_norm]; exact Metric.mem_closedBall.1 hy
    obtain ⟨Ln, hLndef⟩ : ∃ Ln : ℕ, Ln = ⌈(n : ℝ) ^ (1 / 2 : ℝ) * (ψ x₀ - η)⌉₊ := ⟨_, rfl⟩
    have hLn1 : (n : ℝ) ^ (1 / 2 : ℝ) * (ψ x₀ - η) ≤ Ln := by rw [hLndef]; exact Nat.le_ceil _
    have hLn2 : (Ln : ℝ) < (n : ℝ) ^ (1 / 2 : ℝ) * (ψ x₀ - η) + 1 := by
      rw [hLndef]; exact Nat.ceil_lt_add_one (mul_nonneg hsq0 (by linarith))
    -- the points of `A_n` of height `≥ L_n` below `y` lie in the simplex
    have hincl : qLinearMap w v '' (A n ∩ interior (peel φ (A n) Ln) ∩ {z | y - z ∈ wvCone w v}) ⊆
        ((qLinearMap w v x₀ + pt κ κ) +ᵥ ndsSimplex (pt (⟪ξ, w⟫_ℝ / h) (⟪ξ, v⟫_ℝ / h))) ∩
          qLinearMap w v '' A n := by
      rintro _ ⟨z, ⟨⟨hzA, hzint⟩, hzq⟩, rfl⟩
      refine ⟨?_, z, hzA, rfl⟩
      have hzq' : y - z ∈ wvCone w v := hzq
      have hne := height_ne_top (φ := φ) (hfin n) z
      have hzval : ψ x₀ - η ≤ u n z := by
        have h6 := ENat.toNat_le_toNat (coe_le_height_of_mem_interior_peel hzint) hne
        rw [ENat.toNat_coe] at h6
        have h7 : (Ln : ℝ) ≤ ((height φ (A n) z).toNat : ℝ) := by exact_mod_cast h6
        rw [hu]
        calc ψ x₀ - η = (n : ℝ) ^ (-(1 / 2 : ℝ)) * ((n : ℝ) ^ (1 / 2 : ℝ) * (ψ x₀ - η)) := by
              rw [← mul_assoc, hrn, one_mul]
          _ ≤ (n : ℝ) ^ (-(1 / 2 : ℝ)) * ((height φ (A n) z).toNat : ℝ) :=
              mul_le_mul_of_nonneg_left (hLn1.trans h7) hr0
      have hzR : ‖z - x₀‖ ≤ R₀ := by
        rw [← dist_eq_norm]; exact Metric.mem_closedBall.1 (hR₀ (hAU n hzA))
      have t1 : ‖z - x₀‖ ≤ ‖y - z‖ + ‖y - x₀‖ := by
        calc ‖z - x₀‖ = ‖(y - x₀) - (y - z)‖ := by congr 1; abel
          _ ≤ ‖y - x₀‖ + ‖y - z‖ := norm_sub_le _ _
          _ = _ := add_comm _ _
      have t2 : ‖y - z‖ ≤ ‖y - x₀‖ + ‖z - x₀‖ := by
        calc ‖y - z‖ = ‖(y - x₀) - (z - x₀)‖ := by congr 1; abel
          _ ≤ _ := norm_sub_le _ _
      -- localization by the drop: `|z - x₀| < r₁`
      have hzr : ‖z - x₀‖ < r₁ := by
        by_contra hcon
        rw [not_lt] at hcon
        have hmemK : z ∈ Metric.thickening ρ K₁ := by
          rw [Metric.mem_thickening_iff]
          refine ⟨x₀ - (y - z), ?_, ?_⟩
          · rw [hK₁def]
            exact ⟨y - z, ⟨hzq', by linarith, by linarith⟩, rfl⟩
          · rw [dist_eq_norm, show z - (x₀ - (y - z)) = y - x₀ by abel]
            linarith
        have := h1 z hmemK
        linarith
      -- localization by the test function
      have hzG : u n z < ψ x₀ + ⟪ξ, z - x₀⟫_ℝ + θ * ‖z - x₀‖ + η' :=
        h2 z (Metric.self_subset_thickening hρ₂ _
          (Metric.mem_closedBall.2 (by rw [dist_eq_norm]; exact hzr.le)))
      have hzx : ⟪ξ, z - x₀⟫_ℝ = -⟪ξ, x₀ - z⟫_ℝ := by rw [← inner_neg_right, neg_sub]
      have hI'b : -(‖ξ‖ * ‖y - x₀‖) ≤ ⟪ξ, x₀ - y⟫_ℝ := by
        have h6 := neg_abs_le ⟪ξ, x₀ - y⟫_ℝ
        have h7 := abs_real_inner_le_norm ξ (x₀ - y)
        rw [norm_sub_rev] at h7
        linarith
      have hIsplit : ⟪ξ, x₀ - z⟫_ℝ = ⟪ξ, y - z⟫_ℝ + ⟪ξ, x₀ - y⟫_ℝ := by
        rw [← inner_add_right]
        congr 1
        abel
      have hamu : μ * ‖y - z‖ ≤ ⟪ξ, y - z⟫_ℝ := by
        rw [hμdef]
        exact min_mul_norm_le_inner hc' hw1 hv1 (by rw [← hμdef]; exact hμ.le) hzq'
      have hT : ⟪ξ, x₀ - z⟫_ℝ < η + η' + θ * ‖z - x₀‖ := by linarith
      have hI := inner_le_of_taylor hμ hθ.le hθμ hθD (norm_nonneg ξ) (norm_nonneg (y - z))
        (norm_nonneg (y - x₀)) (hyx.trans hδη) hη'η hη'def hamu hI'b hIsplit t1 hT
      have hLy' := hLy y (Metric.closedBall_subset_closedBall hδL' hy)
      exact mem_simplex hc' hh hzq' ((le_abs_self _).trans hLy'.1) ((le_abs_self _).trans hLy'.2)
        (by rw [hκab, hhdef]; linarith)
    have hH : height φ (A n) y ≤ Ln + longestChain (((qLinearMap w v x₀ + pt κ κ) +ᵥ
        ndsSimplex (pt (⟪ξ, w⟫_ℝ / h) (⟪ξ, v⟫_ℝ / h))) ∩ qLinearMap w v '' A n) := by
      refine (hDPP n Ln y).trans ?_
      gcongr
      exact longestChain_mono hincl
    have hfinS : (((qLinearMap w v x₀ + pt κ κ) +ᵥ ndsSimplex (pt (⟪ξ, w⟫_ℝ / h) (⟪ξ, v⟫_ℝ / h))) ∩
        qLinearMap w v '' A n).Finite := ((hfin n).image _).subset inter_subset_right
    have hCh := (longestChain_le_encard _).trans_lt hfinS.encard_lt_top
    obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.1 hCh.ne
    have hkb := rpow_neg_half_mul_toNat_le (le_refl _) h5 ENNReal.ofReal_ne_top h3
    rw [← hk, ENat.toNat_coe, ENNReal.toReal_ofReal hsh.le] at hkb
    rw [← hk, show ((Ln : ℕ∞) + (k : ℕ∞)) = ((Ln + k : ℕ) : ℕ∞) by push_cast; rfl] at hH
    have hHn := ENat.toNat_le_toNat hH (ENat.coe_ne_top _)
    rw [ENat.toNat_coe] at hHn
    have hcast : ((height φ (A n) y).toNat : ℝ) ≤ (Ln : ℝ) + (k : ℝ) := by exact_mod_cast hHn
    rw [hu]
    have e1 : (n : ℝ) ^ (-(1 / 2 : ℝ)) * Ln ≤
        (n : ℝ) ^ (-(1 / 2 : ℝ)) * ((n : ℝ) ^ (1 / 2 : ℝ) * (ψ x₀ - η) + 1) :=
      mul_le_mul_of_nonneg_left hLn2.le hr0
    have e2 : (n : ℝ) ^ (-(1 / 2 : ℝ)) * ((n : ℝ) ^ (1 / 2 : ℝ) * (ψ x₀ - η) + 1) =
        (ψ x₀ - η) + (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
      rw [mul_add, ← mul_assoc, hrn, one_mul, mul_one]
    have e3 := mul_le_mul_of_nonneg_left hcast hr0
    rw [mul_add] at e3
    linarith
  have hfin2 := upperHalfRelaxedLimit_le_of_eventually_le hδ hfinal
  rw [← hm] at hfin2
  have h3 := EReal.coe_le_coe_iff.1 hfin2
  rw [hεdef, hhdef] at h3
  have key : η * 1 ≤ η * ((1 + τ) * s + τ / 4) := by linarith
  exact le_of_mul_le_mul_left key hη

/-- **The claim for one cone**: under the hypotheses of `one_le_of_backwardConeDrop`,
`⟨Dψ(x₀), v⟩⟨Dψ(x₀), w⟩ ≤ (w × v) f(x₀)`. -/
theorem mul_le_cross_mul_of_backwardConeDrop {φ : PlanarNorm} {U : Set Plane} {f : Plane → ℝ} (hU : IsOpen U)
    (hUb : Bornology.IsBounded U) (hf : IsAdmissibleDensity U f) {A : ℕ → Set Plane}
    (hfin : ∀ n, (A n).Finite) (hAU : ∀ n, A n ⊆ U) {u : ℕ → Plane → ℝ}
    (hu : ∀ n y, u n y = (n : ℝ) ^ (-(1 / 2 : ℝ)) * ((height φ (A n) y).toNat : ℝ))
    {w v : Plane} (hw1 : ‖w‖ = 1) (hv1 : ‖v‖ = 1) (hc : 0 < cross w v)
    (hDPP : ∀ (n L : ℕ) (y : Plane), height φ (A n) y ≤ L + longestChain (qLinearMap w v ''
      (A n ∩ interior (peel φ (A n) L) ∩ {z | y - z ∈ wvCone w v})))
    {g : Plane → ℝ}
    (hgval : ∀ z : Plane, z 0 • w + z 1 • v ∈ U → g z = cross w v * f (z 0 • w + z 1 • v))
    (hchain : ∀ v' : Plane, 0 < v' 0 → 0 < v' 1 → ∀ x' : Plane,
      limsup (fun n : ℕ => (longestChain ((x' +ᵥ ndsSimplex v') ∩ qLinearMap w v '' A n) : ℝ≥0∞) /
          (n : ℝ≥0∞) ^ (1 / 2 : ℝ)) atTop ≤
        ((⨆ y ∈ x' +ᵥ ndsSimplex v', ENNReal.ofReal (g y)) / ENNReal.ofReal (v' 0 * v' 1)) ^ (1 / 2 : ℝ))
    {x₀ : Plane} (hx₀ : x₀ ∈ U) {ψ : Plane → ℝ} (hψ : DifferentiableAt ℝ ψ x₀)
    (htouch : TouchesFromAboveEReal ψ (upperHalfRelaxedLimit u) x₀)
    (hα : 0 < ⟪gradient ψ x₀, v⟫_ℝ) (hβ : 0 < ⟪gradient ψ x₀, w⟫_ℝ)
    (hdrop : ∀ q ∈ wvCone w v, q ≠ 0 → upperHalfRelaxedLimit u (x₀ - q) < upperHalfRelaxedLimit u x₀) :
    ⟪gradient ψ x₀, v⟫_ℝ * ⟪gradient ψ x₀, w⟫_ℝ ≤ cross w v * f x₀ := by
  by_contra hlt
  rw [not_le] at hlt
  have hP : 0 < ⟪gradient ψ x₀, v⟫_ℝ * ⟪gradient ψ x₀, w⟫_ℝ := mul_pos hα hβ
  have hf0 : 0 < f x₀ := hf.2.1 x₀ hx₀
  obtain ⟨F, hFdef⟩ : ∃ F, F = (f x₀ + ⟪gradient ψ x₀, v⟫_ℝ * ⟪gradient ψ x₀, w⟫_ℝ / cross w v) / 2 :=
    ⟨_, rfl⟩
  have e : cross w v * (⟪gradient ψ x₀, v⟫_ℝ * ⟪gradient ψ x₀, w⟫_ℝ / cross w v) =
      ⟪gradient ψ x₀, v⟫_ℝ * ⟪gradient ψ x₀, w⟫_ℝ := mul_div_cancel₀ _ hc.ne'
  have hlt' : f x₀ < ⟪gradient ψ x₀, v⟫_ℝ * ⟪gradient ψ x₀, w⟫_ℝ / cross w v := by
    rw [lt_div_iff₀ hc]; linarith
  have hF : f x₀ < F := by rw [hFdef]; linarith
  have hcF : cross w v * F < ⟪gradient ψ x₀, v⟫_ℝ * ⟪gradient ψ x₀, w⟫_ℝ := by
    rw [hFdef]; linarith
  obtain ⟨s, hsdef⟩ : ∃ s, s = Real.sqrt (cross w v * F / (⟪gradient ψ x₀, v⟫_ℝ * ⟪gradient ψ x₀, w⟫_ℝ)) :=
    ⟨_, rfl⟩
  have hs0 : 0 ≤ s := by rw [hsdef]; exact Real.sqrt_nonneg _
  have hs1 : s < 1 := by
    rw [hsdef, ← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (div_nonneg (mul_pos hc (hf0.trans hF)).le hP.le) ((div_lt_one hP).2 hcF)
  have hkey := one_le_of_backwardConeDrop hU hUb hf hfin hAU hu hw1 hv1 hc hDPP hgval hchain hx₀ hψ htouch
    hα hβ hdrop (τ := (1 - s) / 4) hF (by linarith) (by linarith)
  rw [← hsdef] at hkey
  have : (1 - s) / 4 * s ≤ (1 - s) / 4 := by nlinarith
  nlinarith

end Prop43Conditional

open Prop43Conditional in
/-- **Proposition 4.3, conditional form** (`Prop43ConditionalStmt`
with the localization supplied by the backward-cone drop): from the literature input `LongestChainBoxInput` (through Proposition 3.2, `prop32`). The event
is the intersection over the countable set `𝒩*` (`PlanarNorm.countable_cornerSet`) of the events of Proposition 3.2
for the image processes `L_{Q_p}(X_{nf})`, with the a.s. finiteness of the `X_{nf}` and `X_{nf} ⊆ U`. -/
theorem prop43Conditional (hI : LongestChainBoxInput) : Prop43ConditionalStmt.{u} := by
  intro φ U f hU hUb hf Ω _ P _ X hX
  choose! g hg0 hgM hgloc hgval hgmap using fun p (hp : p ∈ φ.cornerSet) =>
    prop61ImageIntensityStep_holds φ p hp U f hU hf
  have hY : ∀ p ∈ φ.cornerSet, ∀ n : ℕ, IsPoissonPointProcess P
      (fun ω => qLinearMap (φ.flatW p) (φ.flatV p) '' X n ω)
      (poissonIntensity Set.univ fun z => (n : ℝ) * g p z) := fun p hp n => by
    rw [← hgmap p hp n]
    exact (hX n).image (lemma42LinearBijectionStep_holds φ p hp).1 (lemma42LinearBijectionStep_holds φ p hp).2
  have h32 := (ae_ball_iff φ.countable_cornerSet).2 fun p hp =>
    prop32 hI (g p) (hg0 p hp) (hgloc p hp) Ω P
      (fun n ω => qLinearMap (φ.flatW p) (φ.flatV p) '' X n ω) (hY p hp)
  have hsub : ∀ᵐ ω ∂P, ∀ n, X n ω ⊆ U := ae_all_iff.2 fun n =>
    ((hX n).ae_inter_eq_empty_of_measure_eq_zero hU.measurableSet.compl (by
      rw [poissonIntensity_apply _ _ hU.measurableSet.compl, compl_inter_self]; simp)).mono
      fun ω hω => by rwa [← sdiff_eq, sdiff_eq_empty] at hω
  have hfin : ∀ᵐ ω ∂P, ∀ n, (X n ω).Finite := ae_all_iff.2 fun n =>
    ((hX n).ae_finite_inter MeasurableSet.univ (hf.poissonIntensity_lt_top hUb n univ)).mono
      fun ω hω => by rwa [inter_univ] at hω
  filter_upwards [h32, hsub, hfin] with ω h32ω hsubω hfinω
  refine ⟨(upperSemicontinuous_upperHalfRelaxedLimit _).upperSemicontinuousOn _, ?_⟩
  intro x₀ hx₀ ψ hψ htouch hdrop
  have hcore : ∀ p ∈ φ.cornerSet, 0 < ⟪gradient ψ x₀, φ.flatV p⟫_ℝ → 0 < ⟪gradient ψ x₀, φ.flatW p⟫_ℝ →
      ⟪gradient ψ x₀, φ.flatV p⟫_ℝ * ⟪gradient ψ x₀, φ.flatW p⟫_ℝ ≤
        cross (φ.flatW p) (φ.flatV p) * f x₀ := by
    intro p hp hα hβ
    obtain ⟨hw1, hv1, hQ⟩ := isExtremalPair_flatCone hp
    exact mul_le_cross_mul_of_backwardConeDrop (u := fun n => rescaledHeight φ n (X n ω)) hU hUb hf hfinω
      hsubω (fun n y => rfl) hw1 hv1
      (ConeReduction.cross_flatW_flatV_pos hp)
      (fun n L y => by
        have := height_le_add_longestChain (hfinω n) hp L y
        rw [hQ] at this
        exact this)
      (hgval p hp) (h32ω p hp) hx₀ hψ.differentiableAt htouch hα hβ
      (fun q hq hq0 => hdrop p hp hα hβ q (by rw [hQ]; exact hq) hq0)
  have hf0 := hf.2.1 x₀ hx₀
  refine effHamiltonian_le_of_forall hf0.le fun p hp => ?_
  have hc := ConeReduction.cross_flatW_flatV_pos hp
  have hcr : |cross (φ.flatV p) (φ.flatW p)| = cross (φ.flatW p) (φ.flatV p) := by
    rw [show cross (φ.flatV p) (φ.flatW p) = -cross (φ.flatW p) (φ.flatV p) by unfold cross; ring, abs_neg,
      abs_of_pos hc]
  rw [hcr, div_le_iff₀ hc]
  rcases le_or_gt (⟪gradient ψ x₀, φ.flatV p⟫_ℝ * ⟪gradient ψ x₀, φ.flatW p⟫_ℝ) 0 with h0 | h0
  · have := mul_pos hf0 hc
    linarith
  · rcases pos_and_pos_or_neg_and_neg_of_mul_pos h0 with ⟨hα, hβ⟩ | ⟨hα, hβ⟩
    · have := hcore p hp hα hβ
      linarith
    · have hnp := PlanarNorm.neg_mem_cornerSet_iff.2 hp
      obtain ⟨hwn, hvn⟩ := PlanarNorm.flatW_neg_and_flatV_neg (φ := φ) p
      have h1 := hcore (-p) hnp (by rw [hvn, inner_neg_right]; linarith)
        (by rw [hwn, inner_neg_right]; linarith)
      rw [hvn, hwn, inner_neg_right, inner_neg_right, neg_mul_neg,
        show cross (-φ.flatW p) (-φ.flatV p) = cross (φ.flatW p) (φ.flatV p) by simp [cross]] at h1
      linarith

/-! ## The drop hypothesis is satisfiable: quasi-concave limits -/

/-- If `⟨Dψ(x₀), e⟩ < 0`, then `ψ(x₀ + t e) < ψ(x₀)` for all small `t > 0`. -/
lemma Prop43Conditional.eventually_lt_of_inner_neg {ψ : Plane → ℝ} {x₀ e : Plane} (hψ : DifferentiableAt ℝ ψ x₀)
    (he : ⟪gradient ψ x₀, e⟫_ℝ < 0) : ∀ᶠ t in 𝓝[>] (0 : ℝ), ψ (x₀ + t • e) < ψ x₀ := by
  have hlim := (hasDerivAt_line hψ e).tendsto_slope_zero_right
  filter_upwards [hlim.eventually (gt_mem_nhds he), self_mem_nhdsWithin] with t ht htpos
  simp only [zero_add, zero_smul, add_zero, smul_eq_mul] at ht
  have htpos' : (0 : ℝ) < t := htpos
  by_contra hneg
  rw [not_lt] at hneg
  nlinarith [inv_pos.2 htpos']

/-- **Quasi-concave functions have the backward-cone drops** (`BackwardConeDrop`): if `u` is quasi-concave on `ℝ²` (convex superlevel sets) and a function `ψ`
differentiable at `x₀` touches `u` from above at `x₀` with `⟨Dψ(x₀), v_p⟩ > 0` and `⟨Dψ(x₀), w_p⟩ > 0`, `p ∈ 𝒩*`,
then `u(z) < u(x₀)` for every `z ∈ (x₀ - Q_p) \ {x₀}`. Proof: if `u(x₀ - q) ≥ u(x₀)` for some `0 ≠ q ∈ Q_p`, the
segment `[x₀, x₀ - q]` lies in the convex superlevel set `{u ≥ u(x₀)}`, so `ψ(x₀ - tq) ≥ u(x₀ - tq) ≥ ψ(x₀)` for small
`t > 0`, while `⟨Dψ(x₀), q⟩ > 0` forces `ψ(x₀ - tq) < ψ(x₀)`. -/
theorem backwardConeDrop_of_quasiconcaveOn {φ : PlanarNorm} {u : Plane → EReal} {x₀ p : Plane}
    {ψ : Plane → ℝ} (hqc : QuasiconcaveOn ℝ univ u) (hp : p ∈ φ.cornerSet) (hψ : DifferentiableAt ℝ ψ x₀)
    (htouch : TouchesFromAboveEReal ψ u x₀) (hα : 0 < ⟪gradient ψ x₀, φ.flatV p⟫_ℝ)
    (hβ : 0 < ⟪gradient ψ x₀, φ.flatW p⟫_ℝ) : BackwardConeDrop φ u x₀ p := by
  intro q hq hq0
  obtain ⟨r, hr, hle, hm⟩ := htouch
  by_contra hcon
  rw [not_lt] at hcon
  obtain ⟨-, -, hQ⟩ := isExtremalPair_flatCone hp
  rw [hQ] at hq
  obtain ⟨a, b, ha, hb, rfl⟩ := hq
  -- `⟨Dψ(x₀), q⟩ > 0`
  have hpos : 0 < ⟪gradient ψ x₀, a • φ.flatW p + b • φ.flatV p⟫_ℝ := by
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
    by_contra hneg
    rw [not_lt] at hneg
    have h1 := mul_nonneg ha hβ.le
    have h2 := mul_nonneg hb hα.le
    have ha0 : a = 0 := by
      rcases mul_eq_zero.1 (show a * ⟪gradient ψ x₀, φ.flatW p⟫_ℝ = 0 by linarith) with h | h
      · exact h
      · exact absurd h hβ.ne'
    have hb0 : b = 0 := by
      rcases mul_eq_zero.1 (show b * ⟪gradient ψ x₀, φ.flatV p⟫_ℝ = 0 by linarith) with h | h
      · exact h
      · exact absurd h hα.ne'
    exact hq0 (by rw [ha0, hb0, zero_smul, zero_smul, add_zero])
  set q := a • φ.flatW p + b • φ.flatV p with hqdef
  have hneg : ⟪gradient ψ x₀, -q⟫_ℝ < 0 := by rw [inner_neg_right]; linarith
  have hc : 0 < min 1 (r / (‖q‖ + 1)) := lt_min one_pos (div_pos hr (by positivity))
  obtain ⟨t, ⟨htψ, htc⟩, htpos⟩ := ((Prop43Conditional.eventually_lt_of_inner_neg hψ hneg).and
    ((gt_mem_nhds hc).filter_mono nhdsWithin_le_nhds)).and self_mem_nhdsWithin |>.exists
  have htpos' : (0 : ℝ) < t := htpos
  have ht1 : t ≤ 1 := htc.le.trans (min_le_left _ _)
  have htr : t * (‖q‖ + 1) < r := (lt_div_iff₀ (by positivity)).1 (htc.trans_le (min_le_right _ _))
  -- the segment `[x₀, x₀ - q]` lies in `{u ≥ u(x₀)}`
  have hseg := (hqc (u x₀)) ⟨trivial, le_rfl⟩ ⟨trivial, hcon⟩ (by linarith : (0 : ℝ) ≤ 1 - t) htpos'.le
    (by ring)
  have hpt : (1 - t) • x₀ + t • (x₀ - q) = x₀ + t • -q := by
    rw [smul_sub, sub_smul, one_smul, smul_neg]
    abel
  rw [hpt] at hseg
  have hball : x₀ + t • -q ∈ Metric.closedBall x₀ r := by
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, norm_neg, Real.norm_eq_abs,
      abs_of_pos htpos']
    nlinarith [norm_nonneg q]
  have h1 := hseg.2.trans (hle _ hball)
  rw [← hm] at h1
  have h2 := EReal.coe_le_coe_iff.1 h1
  linarith

/-- If `u` is quasi-concave on `ℝ²`, it has the backward-cone drops of the subsolution argument in every `U`
(`HasBackwardConeDrops`): the hypothesis of `Thm11ConditionalStmt` holds whenever, almost surely, the upper
half-relaxed limit `u^*` is quasi-concave. -/
theorem hasBackwardConeDrops_of_quasiconcaveOn {φ : PlanarNorm} {U : Set Plane} {u : Plane → EReal}
    (hqc : QuasiconcaveOn ℝ univ u) : HasBackwardConeDrops φ U u :=
  fun _ _ _ hψ ht _ hp hα hβ => backwardConeDrop_of_quasiconcaveOn hqc hp hψ.differentiableAt ht hα hβ

/-- **Theorem 1.1, conditional form** (`Thm11ConditionalStmt`
with the conditional Proposition 4.3): from the literature input
`LongestChainBoxInput`. Lemma 4.2 (`lemma42_of_prop41_prop31`), Lemma 4.3 in its corrected form
(`lemma43Corrected_of_prop41_prop31`), Proposition 4.4 (`prop44_of_prop61_lemmas`, as in `prop44_final`), Lemma 4.4
(`lemma44_comparison`), the random model (`thm11PoissonRealizationStep`) and the conditional Proposition 4.3
(`prop43Conditional`). -/
theorem thm11Conditional (hI : LongestChainBoxInput) : Thm11ConditionalStmt.{u} :=
  thm11Conditional_of_steps thm11PoissonRealizationStep
    (lemma42_of_prop41_prop31 (prop41 thm21) (prop31_of_input hI))
    (lemma43Corrected_of_prop41_prop31 (prop41 thm21) (prop31_of_input hI)) (prop43Conditional hI)
    (prop44_of_prop61_lemmas (prop61 hI) (lemma71 (lemma62 thm21) thm21) (lemma72Exists lemma76) lemma73)
    lemma44_comparison

end ParetoPeeling
