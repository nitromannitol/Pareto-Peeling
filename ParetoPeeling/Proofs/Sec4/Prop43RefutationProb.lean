import ParetoPeeling.Steps.Sec4.Prop43Refutation
import ParetoPeeling.Steps.Sec4.Lemma43
import ParetoPeeling.Proofs.Sec3.LongestChain

/-! # Proposition 4.3 is false: the probabilistic steps (P1), (P2)

This file proves `Prop43RefAntidiagChainStep` ((P1), (P2); the step is stated in
`ParetoPeeling/Steps/Sec4/Prop43Refutation.lean`) from the admitted literature input `LongestChainBoxInput`
([Cal16, Theorem 3]), through Proposition 3.1 (`prop:longest-chain-convergence`,
`prop31_of_input`) and its proved no-ties step (`prop31NoTiesStep_holds`).

**Route.** Let `σ(z₁, z₂) = (z₁, -z₂)` (`reflectSnd`, a linear isometry, hence Lebesgue measure preserving). By the
mapping theorem (`IsPoissonPointProcess.image`), `σ(X_{nf})` is a Poisson process in `ℝ²` of intensity
`n g`, `g = 1_{σ⁻¹(U)} f ∘ σ` (`reflectDensity`, `map_reflectSnd_poissonIntensity`), and `g ∈ L^∞(ℝ²)`. `σ` maps strict
anti-diagonal chains (`IsAntidiagChain`) to chains of the component-wise order (eq. `eq:component-wise-order`)
and the box `R = [a, b] × [c, d]` onto `σ(R) = [a, b] × [-d, -c]`, a coordinate rectangle of the same area.
* (P2), upper bound: if `f ≤ λ` on `R ∩ U` then `sup_{σ(R)} g ≤ λ`, and Proposition 3.1 bounds
  `limsup n^{-1/2} ℓ(σ(X_{nf}) ∩ σ(R))` by `2 √(λ |R|) < 2 √(λ |R|) + θ`.
* (P1), lower bound: if `R ⊆ U` and `f ≥ λ` on `R` then `inf_{σ(R)} g ≥ λ`, and Proposition 3.1 gives a chain of
  `σ(X_{nf}) ∩ σ(R)` with more than `(2 √(λ |R|) - θ) √n` points eventually; a finite sub-chain of that size, mapped back
  by `σ`, is a strict anti-diagonal chain because a.s. no two points of `σ(X_{nf})` share a coordinate.
-/

open MeasureTheory Filter Set Topology
open scoped ENNReal

namespace ParetoPeeling

namespace Prop43RefutationProb

/-- The reflection `σ(z₁, z₂) = (z₁, -z₂)` of the plane, a linear isometry. It maps the strict anti-diagonal chains
(`Prop43Refutation.IsAntidiagChain`) to chains of the component-wise order (eq. `eq:component-wise-order`). -/
noncomputable def reflectSnd : Plane ≃ₗᵢ[ℝ] Plane :=
  LinearIsometryEquiv.piLpCongrRight 2 ![LinearIsometryEquiv.refl ℝ ℝ, LinearIsometryEquiv.neg ℝ]

@[simp] lemma reflectSnd_zero (z : Plane) : reflectSnd z 0 = z 0 := rfl

@[simp] lemma reflectSnd_one (z : Plane) : reflectSnd z 1 = -z 1 := rfl

@[simp] lemma reflectSnd_reflectSnd (z : Plane) : reflectSnd (reflectSnd z) = z :=
  plane_ext_iff.2 ⟨by simp, by simp⟩

/-- The density `g = 1_{σ⁻¹(U)} f ∘ σ` of the reflected process `σ(X_{nf})`. -/
noncomputable def reflectDensity (U : Set Plane) (f : Plane → ℝ) : Plane → ℝ :=
  (reflectSnd ⁻¹' U).indicator fun z => f (reflectSnd z)

lemma reflectDensity_of_mem {U : Set Plane} {f : Plane → ℝ} {z : Plane} (hz : reflectSnd z ∈ U) :
    reflectDensity U f z = f (reflectSnd z) :=
  indicator_of_mem (show z ∈ reflectSnd ⁻¹' U from hz) _

lemma reflectDensity_of_notMem {U : Set Plane} {f : Plane → ℝ} {z : Plane} (hz : reflectSnd z ∉ U) :
    reflectDensity U f z = 0 :=
  indicator_of_notMem (show z ∉ reflectSnd ⁻¹' U from hz) _

/-- **Mapping of the intensity** under `σ`: `σ_*(n f(x) 1_U(x) dx) = n g(z) dz` on `ℝ²`, `g = 1_{σ⁻¹(U)} f ∘ σ`
(`σ` is an involutive linear isometry, so it preserves Lebesgue measure). -/
lemma map_reflectSnd_poissonIntensity {U : Set Plane} (hU : MeasurableSet U) (f : Plane → ℝ) (n : ℕ) :
    (poissonIntensity U fun x => (n : ℝ) * f x).map reflectSnd =
      poissonIntensity Set.univ fun z => (n : ℝ) * reflectDensity U f z := by
  have hm : Measurable reflectSnd := reflectSnd.continuous.measurable
  ext B hB
  rw [Measure.map_apply hm hB, poissonIntensity_apply _ _ (hm hB), poissonIntensity_apply _ _ hB, inter_univ,
    inter_comm (reflectSnd ⁻¹' B) U, ← setLIntegral_indicator hU]
  have hcomp : ∀ x, U.indicator (fun x => ENNReal.ofReal ((n : ℝ) * f x)) x =
      ENNReal.ofReal ((n : ℝ) * reflectDensity U f (reflectSnd x)) := fun x => by
    by_cases hx : x ∈ U
    · rw [indicator_of_mem hx, reflectDensity_of_mem (by simpa using hx), reflectSnd_reflectSnd]
    · rw [indicator_of_notMem hx, reflectDensity_of_notMem (by simpa using hx), mul_zero, ENNReal.ofReal_zero]
  simp_rw [hcomp]
  exact reflectSnd.measurePreserving.setLIntegral_comp_preimage_emb
    reflectSnd.toHomeomorph.measurableEmbedding (fun z => ENNReal.ofReal ((n : ℝ) * reflectDensity U f z)) B

/-- In `ℕ∞`: if `r < L` (in `ℝ≥0∞`, `r ≥ 0`), then `⌊r⌋ < L`. -/
lemma natCast_floor_lt_of_ofReal_lt {r : ℝ} (hr : 0 ≤ r) {L : ℕ∞} (h : ENNReal.ofReal r < (L : ℝ≥0∞)) :
    ((⌊r⌋₊ : ℕ) : ℕ∞) < L := by
  cases L using ENat.recTopCoe with
  | top => exact ENat.coe_lt_top _
  | coe m =>
    rw [ENat.toENNReal_coe, ← ENNReal.ofReal_natCast, ENNReal.ofReal_lt_ofReal_iff_of_nonneg hr] at h
    exact ENat.coe_lt_coe.2 ((Nat.floor_lt hr).2 h)

lemma natCast_succ_le_of_lt {k : ℕ} {m : ℕ∞} (h : (k : ℕ∞) < m) : ((k + 1 : ℕ) : ℕ∞) ≤ m := by
  cases m using ENat.recTopCoe with
  | top => exact le_top
  | coe m => exact ENat.coe_le_coe.2 (Nat.succ_le_of_lt (ENat.coe_lt_coe.1 h))

end Prop43RefutationProb

namespace Prop43Refutation

open Prop43RefutationProb

universe u

/-- **Step (P1), (P2) holds** (Proposition 3.1 for strict anti-diagonal chains in coordinate boxes)
from the literature input `LongestChainBoxInput` ([Cal16, Theorem 3]): Proposition 3.1 (`prop31_of_input`) applied to
the reflected processes `σ(X_{nf})` of intensity `n · 1_{σ⁻¹(U)} f ∘ σ`, and the a.s. absence of ties
(`prop31NoTiesStep_holds`). -/
theorem prop43RefAntidiagChainStep_holds (hI : LongestChainBoxInput) : Prop43RefAntidiagChainStep.{u} := by
  intro U f hU hUb hf Ω _ P _ X hX
  obtain ⟨Cf, hCf⟩ := hf.1
  have hUm : MeasurableSet (reflectSnd ⁻¹' U) := (hU.preimage reflectSnd.continuous).measurableSet
  have hg0 : ∀ z, 0 ≤ reflectDensity U f z := fun z => by
    by_cases hz : reflectSnd z ∈ U
    · rw [reflectDensity_of_mem hz]; exact (hf.2.1 _ hz).le
    · rw [reflectDensity_of_notMem hz]
  have hgM : ∀ z, reflectDensity U f z ≤ max Cf 0 := fun z => by
    by_cases hz : reflectSnd z ∈ U
    · rw [reflectDensity_of_mem hz]; exact (hCf _ hz).trans (le_max_left _ _)
    · rw [reflectDensity_of_notMem hz]; exact le_max_right _ _
  have hgloc : ∀ K : Set Plane, IsCompact K → MemLp (reflectDensity U f) ⊤ (volume.restrict K) := fun K _ => by
    have hmeas : AEMeasurable (reflectDensity U f) (volume.restrict K) :=
      (aemeasurable_indicator_iff hUm).2
        ((hf.2.2.comp reflectSnd.continuous.continuousOn fun z hz => hz).aemeasurable hUm)
    refine memLp_top_of_bound hmeas.aestronglyMeasurable (max Cf 0) (ae_of_all _ fun z => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hg0 z)]
    exact hgM z
  have hY : ∀ n : ℕ, IsPoissonPointProcess P (fun ω => reflectSnd '' X n ω)
      (poissonIntensity Set.univ fun z => (n : ℝ) * reflectDensity U f z) := fun n => by
    rw [← map_reflectSnd_poissonIntensity hU.measurableSet f n]
    exact (hX n).image reflectSnd.continuous.measurable reflectSnd.injective
  have h31 := prop31_of_input hI (reflectDensity U f) hg0 hgloc Ω P (fun n ω => reflectSnd '' X n ω) hY
  have hNT : ∀ᵐ ω ∂P, ∀ n : ℕ, ∀ y ∈ reflectSnd '' X n ω, ∀ y' ∈ reflectSnd '' X n ω,
      (y 0 = y' 0 ∨ y 1 = y' 1) → y = y' := by
    refine ae_all_iff.2 fun n => ?_
    refine prop31NoTiesStep_holds Ω P _ _ (hY n) fun K _ => ⟨(n : ℝ) * max Cf 0, fun B hB _ => ?_⟩
    rw [poissonIntensity_apply _ _ hB, inter_univ, ← setLIntegral_const]
    exact lintegral_mono fun z =>
      ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hgM z) (Nat.cast_nonneg _))
  filter_upwards [h31, hNT] with ω h31ω hNTω
  intro a b c d hab hcd lam hlam θ hθ
  set B : Set Plane := rect (pt a (-d)) (pt b (-c)) with hBdef
  have hmemB : ∀ z, z ∈ B ↔ reflectSnd z ∈ rect (pt a c) (pt b d) := fun z => by
    simp only [hBdef, rect, mem_setOf_eq, pt_zero, pt_one, reflectSnd_zero, reflectSnd_one]
    constructor <;> rintro ⟨h1, h2, h3, h4⟩ <;> exact ⟨h1, h2, by linarith, by linarith⟩
  have hA : 0 ≤ (b - a) * (d - c) := mul_nonneg (by linarith) (by linarith)
  have hvolB : volume B = ENNReal.ofReal ((b - a) * (d - c)) := by
    rw [hBdef, volume_rect, ENNReal.ofReal_mul (by linarith : (0 : ℝ) ≤ b - a)]
    simp only [pt_zero, pt_one]
    rw [show -c - -d = d - c by ring]
  have hsq := Real.sqrt_nonneg (lam * ((b - a) * (d - c)))
  obtain ⟨hup, hlow⟩ := h31ω B (rect_mem_coordRectangles _ _)
  constructor
  · -- (P2): the upper bound
    intro hfle
    have hsup : (⨆ x ∈ B, ENNReal.ofReal (reflectDensity U f x)) ≤ ENNReal.ofReal lam :=
      iSup₂_le fun x hx => by
        refine ENNReal.ofReal_le_ofReal ?_
        by_cases hxU : reflectSnd x ∈ U
        · rw [reflectDensity_of_mem hxU]; exact hfle _ ((hmemB x).1 hx) hxU
        · rw [reflectDensity_of_notMem hxU]; exact hlam
    have h2 : 2 * (⨆ x ∈ B, ENNReal.ofReal (reflectDensity U f x)) ^ (1 / 2 : ℝ) * volume B ^ (1 / 2 : ℝ) ≤
        ENNReal.ofReal (2 * Real.sqrt (lam * ((b - a) * (d - c)))) := by
      rw [← two_mul_ofReal_rpow_half lam _ hlam hA, hvolB]
      gcongr
    have h3 : ENNReal.ofReal (2 * Real.sqrt (lam * ((b - a) * (d - c)))) <
        ENNReal.ofReal (2 * Real.sqrt (lam * ((b - a) * (d - c))) + θ) :=
      (ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by linarith)
    filter_upwards [eventually_lt_of_limsup_lt (hup.trans_lt (h2.trans_lt h3)), eventually_ge_atTop 1]
      with n hn hn1
    intro C hC hCchain
    have hs : 0 < Real.sqrt n := Real.sqrt_pos.2 (by exact_mod_cast hn1)
    rw [natCast_rpow_half, ENNReal.div_lt_iff (Or.inl (by simpa using hs)) (Or.inl ENNReal.ofReal_ne_top),
      ← ENNReal.ofReal_mul (by linarith)] at hn
    have hsub : reflectSnd '' C ⊆ reflectSnd '' X n ω ∩ B := by
      rintro _ ⟨p, hp, rfl⟩
      exact ⟨mem_image_of_mem _ (hC hp).1, (hmemB _).2 (by rw [reflectSnd_reflectSnd]; exact (hC hp).2)⟩
    have hchain : IsChain CompLE (reflectSnd '' C) := by
      rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ hpq
      have hpq' : p ≠ q := fun h => hpq (by rw [h])
      rcases hCchain p hp q hq hpq' with h | h
      · left
        simp only [CompLE, reflectSnd_zero, reflectSnd_one]
        constructor <;> linarith [h.1, h.2]
      · right
        simp only [CompLE, reflectSnd_zero, reflectSnd_one]
        constructor <;> linarith [h.1, h.2]
    have hle : (reflectSnd '' C).encard ≤ longestChain (reflectSnd '' X n ω ∩ B) := by
      unfold longestChain
      exact le_iSup₂_of_le (reflectSnd '' C) hsub (le_iSup_of_le hchain le_rfl)
    have hkey : (C.ncard : ℕ∞) ≤ longestChain (reflectSnd '' X n ω ∩ B) := by
      rcases C.finite_or_infinite with hfin | hinf
      · rw [hfin.cast_ncard_eq, ← reflectSnd.injective.encard_image C]
        exact hle
      · rw [hinf.ncard]
        simp
    have h1 : ENNReal.ofReal (C.ncard : ℝ) <
        ENNReal.ofReal ((2 * Real.sqrt (lam * ((b - a) * (d - c))) + θ) * Real.sqrt n) := by
      rw [ENNReal.ofReal_natCast, ← ENat.toENNReal_coe]
      exact lt_of_le_of_lt (ENat.toENNReal_le.2 hkey) hn
    exact ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg (Nat.cast_nonneg _)).1 h1).le
  · -- (P1): the lower bound
    intro hfge
    rcases le_or_gt (2 * Real.sqrt (lam * ((b - a) * (d - c))) - θ) 0 with hneg | hpos
    · refine Eventually.of_forall fun n => ⟨∅, empty_subset _, ?_, finite_empty, ?_⟩
      · intro x hx
        exact absurd hx (notMem_empty x)
      · rw [ncard_empty, Nat.cast_zero]
        exact mul_nonpos_iff.2 (Or.inr ⟨hneg, Real.sqrt_nonneg _⟩)
    have hinf : ENNReal.ofReal lam ≤ ⨅ x ∈ B, ENNReal.ofReal (reflectDensity U f x) :=
      le_iInf₂ fun x hx => by
        have hx' := hfge _ ((hmemB x).1 hx)
        rw [reflectDensity_of_mem hx'.1]
        exact ENNReal.ofReal_le_ofReal hx'.2
    have h2 : ENNReal.ofReal (2 * Real.sqrt (lam * ((b - a) * (d - c)))) ≤
        2 * (⨅ x ∈ B, ENNReal.ofReal (reflectDensity U f x)) ^ (1 / 2 : ℝ) * volume B ^ (1 / 2 : ℝ) := by
      rw [← two_mul_ofReal_rpow_half lam _ hlam hA, hvolB]
      gcongr
    have h3 : ENNReal.ofReal (2 * Real.sqrt (lam * ((b - a) * (d - c))) - θ) <
        ENNReal.ofReal (2 * Real.sqrt (lam * ((b - a) * (d - c)))) :=
      (ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by linarith)
    filter_upwards [eventually_lt_of_lt_liminf (h3.trans_le (h2.trans hlow)), eventually_ge_atTop 1]
      with n hn hn1
    have hs : 0 < Real.sqrt n := Real.sqrt_pos.2 (by exact_mod_cast hn1)
    rw [natCast_rpow_half, ENNReal.lt_div_iff_mul_lt (Or.inl (by simpa using hs)) (Or.inl ENNReal.ofReal_ne_top),
      ← ENNReal.ofReal_mul hpos.le] at hn
    have hr0 : 0 ≤ (2 * Real.sqrt (lam * ((b - a) * (d - c))) - θ) * Real.sqrt n := mul_nonneg hpos.le hs.le
    have hfl := natCast_floor_lt_of_ofReal_lt hr0 hn
    unfold longestChain at hfl
    obtain ⟨C', hfl⟩ := lt_iSup_iff.1 hfl
    obtain ⟨hC'sub, hfl⟩ := lt_iSup_iff.1 hfl
    obtain ⟨hC'ch, hfl⟩ := lt_iSup_iff.1 hfl
    obtain ⟨C'', hC''sub, hC''card⟩ := Set.exists_subset_encard_eq (natCast_succ_le_of_lt hfl)
    have hC''fin : C''.Finite := Set.finite_of_encard_eq_coe hC''card
    have hC''n : C''.ncard = ⌊(2 * Real.sqrt (lam * ((b - a) * (d - c))) - θ) * Real.sqrt n⌋₊ + 1 := by
      rw [Set.ncard_def, hC''card, ENat.toNat_coe]
    refine ⟨reflectSnd '' C'', ?_, ?_, hC''fin.image _, ?_⟩
    · rintro _ ⟨y, hy, rfl⟩
      obtain ⟨⟨x, hx, rfl⟩, hyB⟩ := hC'sub (hC''sub hy)
      exact ⟨by rw [reflectSnd_reflectSnd]; exact hx, (hmemB _).1 hyB⟩
    · rintro _ ⟨y, hy, rfl⟩ _ ⟨y', hy', rfl⟩ hne
      have hne' : y ≠ y' := fun h => hne (by rw [h])
      have hyX := (hC'sub (hC''sub hy)).1
      have hy'X := (hC'sub (hC''sub hy')).1
      have h0 : y 0 ≠ y' 0 := fun h => hne' (hNTω n y hyX y' hy'X (Or.inl h))
      have h1 : y 1 ≠ y' 1 := fun h => hne' (hNTω n y hyX y' hy'X (Or.inr h))
      rcases hC'ch (hC''sub hy) (hC''sub hy') hne' with ⟨h0', h1'⟩ | ⟨h0', h1'⟩
      · left
        simp only [reflectSnd_zero, reflectSnd_one]
        exact ⟨lt_of_le_of_ne h0' h0, neg_lt_neg (lt_of_le_of_ne h1' h1)⟩
      · right
        simp only [reflectSnd_zero, reflectSnd_one]
        exact ⟨lt_of_le_of_ne h0' (Ne.symm h0), neg_lt_neg (lt_of_le_of_ne h1' (Ne.symm h1))⟩
    · rw [Set.ncard_image_of_injective _ reflectSnd.injective, hC''n]
      push_cast
      exact (Nat.lt_floor_add_one _).le

end Prop43Refutation

end ParetoPeeling
