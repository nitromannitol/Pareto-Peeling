import ParetoPeeling.Statements.Section3
import ParetoPeeling.Infra.BorelCantelli
import ParetoPeeling.External.LongestChainBox

/-! # Steps of the proof of Proposition 3.1 (`prop:longest-chain-convergence`)

Proposition 3.1 is cited; its sketch uses the
subadditive ergodic theorem, which needs a nested coupling of the `X_{nf}`. The statement
(`Prop31LongestChainStmt`) quantifies over an ARBITRARY coupling; the cited sources contain only the
fixed-box, constant-intensity case. The proof is therefore split as follows.

Literature input and Poisson-process steps (law level: one process at a time).
* `LongestChainBoxInput` (External/LongestChainBox.lean): [Cal16, Theorem 3] in `d = 2` with `c₂ = 2`:
  complete convergence of `t_n^{-1/2} ℓ(Π_{t_n} ∩ [0,1]²)` to `2`, for any construction of the processes.
* `Prop31PoissonExistenceStep`: Kingman's existence theorem [Kin93, §2.5] for constant intensities.
* `Prop31UpperComparisonStep`, `Prop31LowerComparisonStep`: "the standard coupling of Poisson processes" (superposition [Kin93, §2.2] and colouring [Kin93, §5.1], as in [Cal16, Lemma 3]) combined with the mapping theorem
  [Kin93, §2.3] for the affine order-preserving map `[0,1]² → R`, as in [Cal16, proof of Lemma 2].
* `Prop31NoTiesStep`: two distinct points of a Poisson process with diffuse locally finite mean measure have distinct
  coordinates, almost surely.

Fixed-set almost-sure bounds (proved from the above in Proofs/Sec3/LongestChain.lean, by Borel-Cantelli).
* `Prop31FixedSetUpperStep`: for a measurable `S ⊆ R = [a, b]` with `f ≤ c` a.e. on `S`, a.s.
  `ℓ(X_{nf} ∩ S) ≤ (2 √(c |R|) + ε) √n` for all large `n`.
* `Prop31FixedBoxLowerStep`: if `c ≤ f` on `R`, a.s. `ℓ(X_{nf} ∩ R) ≥ (2 √(c |R|) - ε) √n` for all large `n`.

`prop31_of_steps` (this file) derives the uniform statement over all `B ∈ 𝓑` on one event from the two fixed-set steps
and `Prop31NoTiesStep`: countably many rational boxes, intensities and tolerances; monotonicity of `ℓ` in the set
(`longestChain_mono`); for the upper bound the sets `R ∩ {f ≤ c}` (made measurable through a measurable version of `f`)
replace the box, which gives the pointwise `sup_B f` of the statement for every `B` (approximating `B` by larger boxes
alone would only give `sup` over a neighbourhood, cf. the envelope `f^*` of [Cal16, Lemma 4]); degenerate boxes
(`|B| = 0`) carry chains of length at most one by `Prop31NoTiesStep`.

All Poisson-process steps are proved in Proofs/Sec3/LongestChain.lean (`prop31PoissonExistenceStep_holds`,
`prop31UpperComparisonStep_holds`, `prop31LowerComparisonStep_holds`, `prop31NoTiesStep_holds`), so that Proposition 3.1
follows from the literature input alone: `prop31_of_input : LongestChainBoxInput → Prop31LongestChainStmt`.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace ParetoPeeling

universe u

/-- **Step (Poisson existence)**, Kingman's existence theorem [Kin93, §2.5] for constant intensities: for every
sequence `t_n ≥ 0` there is a probability space carrying, for each `n`, a Poisson point process of constant intensity
`t_n` on `ℝ²` (any joint law, e.g. independent). -/
def Prop31PoissonExistenceStep : Prop :=
  ∀ t : ℕ → ℝ, (∀ n, 0 ≤ t n) →
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (Y : ℕ → Ω → Set Plane),
      ∀ n, IsPoissonPointProcess P (Y n) (poissonIntensity Set.univ fun _ => t n)

/-- **Step (upper comparison of laws)**, the "standard coupling of Poisson processes" (superposition
[Kin93, §2.2], as in [Cal16, Lemma 3]) and the mapping theorem [Kin93, §2.3] for the order-preserving affine map of
`[0,1]²` onto `R = [a, b]` (as in [Cal16, Lemma 2]): if `Y` is a Poisson process whose mean measure is at most `c` times
Lebesgue measure on a measurable `S ⊆ R`, then `ℓ(Y ∩ S)` is stochastically dominated by `ℓ(Z ∩ [0,1]²)`, `Z` a
Poisson process of constant intensity `c |R|`. -/
def Prop31UpperComparisonStep : Prop :=
  ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) (Y : Ω → Set Plane) (μ : Measure Plane),
    IsPoissonPointProcess P Y μ →
    ∀ (Ω' : Type) [MeasurableSpace Ω'] (P' : Measure Ω') (Z : Ω' → Set Plane) (a b : Plane) (c : ℝ),
      a 0 < b 0 → a 1 < b 1 → 0 < c →
      IsPoissonPointProcess P' Z (poissonIntensity Set.univ fun _ => c * ((b 0 - a 0) * (b 1 - a 1))) →
      ∀ S : Set Plane, MeasurableSet S → S ⊆ rect a b →
        (∀ A : Set Plane, MeasurableSet A → μ (A ∩ S) ≤ ENNReal.ofReal c * volume (A ∩ S)) →
        ∀ k : ℕ, P {ω | (k : ℕ∞) ≤ longestChain (Y ω ∩ S)} ≤
          P' {ω | (k : ℕ∞) ≤ longestChain (Z ω ∩ rect 0 (pt 1 1))}

/-- **Step (lower comparison of laws)**, the colouring theorem [Kin93, §5.1] (as in [Cal16, Lemma 3]) and the mapping
theorem [Kin93, §2.3]: if `Y` is a Poisson process whose mean measure is finite on `R = [a, b]` and at least `c` times
Lebesgue measure there, then `ℓ(Y ∩ R)` stochastically dominates `ℓ(Z ∩ [0,1]²)`, `Z` a Poisson process of constant
intensity `c |R|`. -/
def Prop31LowerComparisonStep : Prop :=
  ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) (Y : Ω → Set Plane) (μ : Measure Plane),
    IsPoissonPointProcess P Y μ →
    ∀ (Ω' : Type) [MeasurableSpace Ω'] (P' : Measure Ω') (Z : Ω' → Set Plane) (a b : Plane) (c : ℝ),
      a 0 < b 0 → a 1 < b 1 → 0 < c →
      IsPoissonPointProcess P' Z (poissonIntensity Set.univ fun _ => c * ((b 0 - a 0) * (b 1 - a 1))) →
      μ (rect a b) < ⊤ →
      (∀ A : Set Plane, MeasurableSet A → A ⊆ rect a b → ENNReal.ofReal c * volume A ≤ μ A) →
        ∀ k : ℕ, P {ω | longestChain (Y ω ∩ rect a b) ≤ k} ≤
          P' {ω | longestChain (Z ω ∩ rect 0 (pt 1 1)) ≤ k}

/-- **Step (no ties)**: almost surely, two distinct points of a Poisson process whose mean measure has a locally
bounded density (on each compact `K` there is `C` with `μ(A) ≤ C |A|` for measurable `A ⊆ K`) have distinct first and
distinct second coordinates: each of the `2mN + 1` strips of width `1/N` of `[-m, m]²` has count `≥ 2` with probability
at most `(2Cm/N)²`. Used for the degenerate rectangles `|B| = 0` of Proposition 3.1. -/
def Prop31NoTiesStep : Prop :=
  ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) (Y : Ω → Set Plane) (μ : Measure Plane),
    IsPoissonPointProcess P Y μ →
    (∀ K : Set Plane, IsCompact K → ∃ C : ℝ, ∀ A : Set Plane, MeasurableSet A → A ⊆ K →
      μ A ≤ ENNReal.ofReal C * volume A) →
      ∀ᵐ ω ∂P, ∀ x ∈ Y ω, ∀ y ∈ Y ω, (x 0 = y 0 ∨ x 1 = y 1) → x = y

/-- **Step (fixed-set upper bound)**: for a closed box `R = [a, b]` with `a < b`, a measurable `S ⊆ R` on which `f ≤ c`
a.e., and `ε > 0`, almost surely `ℓ(X_{nf} ∩ S) ≤ (2 √(c |R|) + ε) √n` for all large `n` (any coupling). -/
def Prop31FixedSetUpperStep : Prop :=
  ∀ f : Plane → ℝ, (∀ x, 0 ≤ f x) → (∀ K : Set Plane, IsCompact K → MemLp f ⊤ (volume.restrict K)) →
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → Set Plane),
      (∀ n : ℕ, IsPoissonPointProcess P (X n) (poissonIntensity Set.univ fun x => (n : ℝ) * f x)) →
      ∀ (a b : Plane) (c ε : ℝ), a 0 < b 0 → a 1 < b 1 → 0 < c → 0 < ε →
      ∀ S : Set Plane, MeasurableSet S → S ⊆ rect a b → (∀ᵐ x ∂volume.restrict S, f x ≤ c) →
        ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop, (longestChain (X n ω ∩ S) : ℝ≥0∞) ≤
          ENNReal.ofReal ((2 * Real.sqrt (c * ((b 0 - a 0) * (b 1 - a 1))) + ε) * Real.sqrt n)

/-- **Step (fixed-box lower bound)**: for a closed box `R = [a, b]` with `a < b` on which `c ≤ f`, and `ε > 0`, almost
surely `ℓ(X_{nf} ∩ R) ≥ (2 √(c |R|) - ε) √n` for all large `n` (any coupling). -/
def Prop31FixedBoxLowerStep : Prop :=
  ∀ f : Plane → ℝ, (∀ x, 0 ≤ f x) → (∀ K : Set Plane, IsCompact K → MemLp f ⊤ (volume.restrict K)) →
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → Set Plane),
      (∀ n : ℕ, IsPoissonPointProcess P (X n) (poissonIntensity Set.univ fun x => (n : ℝ) * f x)) →
      ∀ (a b : Plane) (c ε : ℝ), a 0 < b 0 → a 1 < b 1 → 0 < c → 0 < ε → (∀ x ∈ rect a b, c ≤ f x) →
        ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop,
          ENNReal.ofReal ((2 * Real.sqrt (c * ((b 0 - a 0) * (b 1 - a 1))) - ε) * Real.sqrt n) ≤
            (longestChain (X n ω ∩ rect a b) : ℝ≥0∞)

/-! ## Deterministic lemmas -/

lemma natCast_rpow_half (n : ℕ) : (n : ℝ≥0∞) ^ (1 / 2 : ℝ) = ENNReal.ofReal (Real.sqrt n) := by
  rw [← ENNReal.ofReal_natCast, ENNReal.ofReal_rpow_of_nonneg (Nat.cast_nonneg _) (by norm_num),
    Real.sqrt_eq_rpow]

/-- If `u_n ≤ A √n` eventually, then `limsup u_n / n^{1/2} ≤ A`. -/
lemma limsup_div_sqrt_le {u : ℕ → ℕ∞} {A : ℝ} (hA : 0 ≤ A)
    (h : ∀ᶠ n : ℕ in atTop, (u n : ℝ≥0∞) ≤ ENNReal.ofReal (A * Real.sqrt n)) :
    limsup (fun n : ℕ => (u n : ℝ≥0∞) / (n : ℝ≥0∞) ^ (1 / 2 : ℝ)) atTop ≤ ENNReal.ofReal A := by
  refine limsup_le_of_le (by isBoundedDefault) ?_
  filter_upwards [h, eventually_ge_atTop 1] with n hn hn1
  rw [natCast_rpow_half]
  refine ENNReal.div_le_of_le_mul ?_
  rwa [← ENNReal.ofReal_mul hA]

/-- If `A √n ≤ u_n` eventually, then `A ≤ liminf u_n / n^{1/2}`. -/
lemma le_liminf_div_sqrt {u : ℕ → ℕ∞} {A : ℝ}
    (h : ∀ᶠ n : ℕ in atTop, ENNReal.ofReal (A * Real.sqrt n) ≤ (u n : ℝ≥0∞)) :
    ENNReal.ofReal A ≤ liminf (fun n : ℕ => (u n : ℝ≥0∞) / (n : ℝ≥0∞) ^ (1 / 2 : ℝ)) atTop := by
  rcases le_or_gt A 0 with hA | hA
  · simp [ENNReal.ofReal_of_nonpos hA]
  refine le_liminf_of_le (by isBoundedDefault) ?_
  filter_upwards [h, eventually_ge_atTop 1] with n hn hn1
  have hs : 0 < Real.sqrt n := Real.sqrt_pos.2 (by exact_mod_cast hn1)
  rw [natCast_rpow_half, ENNReal.le_div_iff_mul_le (Or.inl (by simpa using hs)) (Or.inl ENNReal.ofReal_ne_top),
    ← ENNReal.ofReal_mul hA.le]
  exact hn

/-- Lebesgue measure of a coordinate rectangle `I × J`. -/
lemma volume_coordBox {I J : Set ℝ} (hI : MeasurableSet I) (hJ : MeasurableSet J) :
    volume {z : Plane | z 0 ∈ I ∧ z 1 ∈ J} = volume I * volume J := by
  have hset : {z : Plane | z 0 ∈ I ∧ z 1 ∈ J} =
      (WithLp.ofLp : Plane → (Fin 2 → ℝ)) ⁻¹' Set.univ.pi ![I, J] := by
    ext z
    simp [Fin.forall_fin_two]
  rw [hset, (PiLp.volume_preserving_ofLp (ι := Fin 2)).measure_preimage
    (MeasurableSet.univ_pi fun i => by fin_cases i <;> simpa).nullMeasurableSet, MeasureTheory.volume_pi_pi,
    Fin.prod_univ_two]
  simp

lemma isClosed_rect (a b : Plane) : IsClosed (rect a b) := by
  have h0 : Continuous fun z : Plane => z 0 := by fun_prop
  have h1 : Continuous fun z : Plane => z 1 := by fun_prop
  simp only [rect, Set.setOf_and]
  exact (isClosed_le continuous_const h0).inter ((isClosed_le h0 continuous_const).inter
    ((isClosed_le continuous_const h1).inter (isClosed_le h1 continuous_const)))

/-- A set with at most one point has no chain of length `2`. -/
lemma longestChain_le_one_of_subsingleton {A : Set Plane} (hA : A.Subsingleton) : longestChain A ≤ 1 := by
  unfold longestChain
  refine iSup₂_le fun C hC => iSup_le fun _ => ?_
  exact Set.encard_le_one_iff.2 fun x y hx hy => hA (hC hx) (hC hy)

/-- A bounded `OrdConnected` set of reals of positive measure lies between its infimum and supremum, contains the open
interval between them, and has measure their difference. -/
lemma ordConnected_interval_facts {I : Set ℝ} (hI : I.OrdConnected) (hb : Bornology.IsBounded I)
    (hpos : 0 < volume I) :
    sInf I < sSup I ∧ I ⊆ Set.Icc (sInf I) (sSup I) ∧ Set.Ioo (sInf I) (sSup I) ⊆ I ∧
      volume I = ENNReal.ofReal (sSup I - sInf I) := by
  have hne : I.Nonempty := nonempty_of_measure_ne_zero hpos.ne'
  have hbb : BddBelow I := hb.bddBelow
  have hba : BddAbove I := hb.bddAbove
  have hsub : I ⊆ Set.Icc (sInf I) (sSup I) := subset_Icc_csInf_csSup hbb hba
  have hIoo : Set.Ioo (sInf I) (sSup I) ⊆ I :=
    IsConnected.Ioo_csInf_csSup_subset ⟨hne, hI.isPreconnected⟩ hbb hba
  have hvol : volume I = ENNReal.ofReal (sSup I - sInf I) :=
    le_antisymm ((measure_mono hsub).trans (Real.volume_Icc).le)
      ((Real.volume_Ioo).symm.le.trans (measure_mono hIoo))
  refine ⟨?_, hsub, hIoo, hvol⟩
  by_contra h
  rw [hvol, ENNReal.ofReal_eq_zero.2 (by linarith)] at hpos
  exact lt_irrefl _ hpos

/-- An `OrdConnected` set of reals of measure zero has at most one point. -/
lemma ordConnected_subsingleton_of_volume_eq_zero {I : Set ℝ} (hI : I.OrdConnected) (h : volume I = 0) :
    I.Subsingleton := by
  intro x hx y hy
  by_contra hxy
  rcases lt_or_gt_of_ne hxy with hlt | hlt
  · have := measure_mono (μ := volume) (hI.out hx hy)
    rw [h, Real.volume_Icc, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at this
    linarith
  · have := measure_mono (μ := volume) (hI.out hy hx)
    rw [h, Real.volume_Icc, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at this
    linarith

lemma two_mul_ofReal_rpow_half (s v : ℝ) (hs : 0 ≤ s) (hv : 0 ≤ v) :
    2 * ENNReal.ofReal s ^ (1 / 2 : ℝ) * ENNReal.ofReal v ^ (1 / 2 : ℝ) =
      ENNReal.ofReal (2 * Real.sqrt (s * v)) := by
  rw [ENNReal.ofReal_rpow_of_nonneg hs (by norm_num), ENNReal.ofReal_rpow_of_nonneg hv (by norm_num),
    ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, Real.sqrt_mul hs, ENNReal.ofReal_mul (by norm_num),
    ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
  simp [mul_assoc]

/-- A continuous-at-`0` function with `h 0 < r` takes a value `< r` at some small `δ > 0` that also satisfies a
given eventual property near `0`. -/
lemma exists_pos_of_continuousAt {h : ℝ → ℝ} (hc : ContinuousAt h 0) {r : ℝ} (hr : h 0 < r) {p : ℝ → Prop}
    (hp : ∀ᶠ x in 𝓝 0, p x) : ∃ δ, 0 < δ ∧ h δ < r ∧ p δ := by
  have H : ∀ᶠ x in 𝓝 (0 : ℝ), h x < r ∧ p x := (hc.eventually (gt_mem_nhds hr)).and hp
  obtain ⟨δ, ⟨h1, h2⟩, h3⟩ := ((eventually_nhdsWithin_of_eventually_nhds H).and
    (self_mem_nhdsWithin : Set.Ioi (0 : ℝ) ∈ 𝓝[>] 0)).exists
  exact ⟨δ, h3, h1, h2⟩

/-- Monotonicity of `ℓ(Y ∩ ·)`, cast to `ℝ≥0∞`. -/
lemma coe_longestChain_inter_mono {Y A B : Set Plane} (h : A ⊆ B) :
    (longestChain (Y ∩ A) : ℝ≥0∞) ≤ (longestChain (Y ∩ B) : ℝ≥0∞) :=
  ENat.toENNReal_le.2 (longestChain_mono (Set.inter_subset_inter_right _ h))

/-- **Upper bound for one realization and one nondegenerate rectangle** (deterministic part of Proposition 3.1):
if, for all rational boxes `R`, rational `c, ε > 0`, `ℓ(Y_n ∩ R ∩ T_c) ≤ (2 √(c |R|) + ε) √n` for large `n`, where
`T_c ⊇ {f ≤ c}`, then `limsup_n n^{-1/2} ℓ(Y_n ∩ B) ≤ 2 (sup_B f)^{1/2} |B|^{1/2}` for every `B = I × J ∈ 𝓑` with
`|B| > 0`. -/
lemma prop31_upper_of_rational {f : Plane → ℝ} {T : ℝ → Set Plane} (hfT : ∀ (c : ℝ) x, f x ≤ c → x ∈ T c)
    {Y : ℕ → Set Plane}
    (hUω : ∀ a0 a1 b0 b1 c ε : ℚ, (a0 : ℝ) < b0 → (a1 : ℝ) < b1 → (0 : ℝ) < c → (0 : ℝ) < ε →
      ∀ᶠ n : ℕ in atTop, (longestChain (Y n ∩ (rect (pt a0 a1) (pt b0 b1) ∩ T c)) : ℝ≥0∞) ≤
        ENNReal.ofReal ((2 * Real.sqrt (c * ((b0 - a0) * (b1 - a1))) + ε) * Real.sqrt n))
    {I J : Set ℝ} (hIo : I.OrdConnected) (hJo : J.OrdConnected) (hIb : Bornology.IsBounded I)
    (hJb : Bornology.IsBounded J) (hpos : volume I * volume J ≠ 0) :
    limsup (fun n : ℕ => (longestChain (Y n ∩ {z : Plane | z 0 ∈ I ∧ z 1 ∈ J}) : ℝ≥0∞) /
        (n : ℝ≥0∞) ^ (1 / 2 : ℝ)) atTop ≤
      2 * (⨆ x ∈ {z : Plane | z 0 ∈ I ∧ z 1 ∈ J}, ENNReal.ofReal (f x)) ^ (1 / 2 : ℝ) *
        volume {z : Plane | z 0 ∈ I ∧ z 1 ∈ J} ^ (1 / 2 : ℝ) := by
  set B := {z : Plane | z 0 ∈ I ∧ z 1 ∈ J} with hBdef
  have hvol : volume B = volume I * volume J := volume_coordBox hIo.measurableSet hJo.measurableSet
  have hIpos : 0 < volume I := pos_iff_ne_zero.2 (left_ne_zero_of_mul hpos)
  have hJpos : 0 < volume J := pos_iff_ne_zero.2 (right_ne_zero_of_mul hpos)
  obtain ⟨hαβ0, hIsub, -, hvI⟩ := ordConnected_interval_facts hIo hIb hIpos
  obtain ⟨hαβ1, hJsub, -, hvJ⟩ := ordConnected_interval_facts hJo hJb hJpos
  have hL0 : 0 < sSup I - sInf I := sub_pos.2 hαβ0
  have hL1 : 0 < sSup J - sInf J := sub_pos.2 hαβ1
  set s := ⨆ x ∈ B, ENNReal.ofReal (f x) with hs
  rcases eq_or_ne s ⊤ with hstop | hstop
  · have hv : volume B ^ (1 / 2 : ℝ) ≠ 0 := by
      rw [hvol, hvI, hvJ]
      exact (ENNReal.rpow_pos (pos_iff_ne_zero.2 (by simpa [hvI, hvJ] using hpos))
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)).ne'
    rw [hstop, ENNReal.top_rpow_of_pos (by norm_num), ENNReal.mul_top two_ne_zero, ENNReal.top_mul hv]
    exact le_top
  have hsf : ∀ x ∈ B, f x ≤ s.toReal := fun x hx =>
    (ENNReal.ofReal_le_iff_le_toReal hstop).1 (le_iSup₂ (f := fun x (_ : x ∈ B) => ENNReal.ofReal (f x)) x hx)
  have hRHS : 2 * s ^ (1 / 2 : ℝ) * volume B ^ (1 / 2 : ℝ) =
      ENNReal.ofReal (2 * Real.sqrt (s.toReal * ((sSup I - sInf I) * (sSup J - sInf J)))) := by
    rw [hvol, hvI, hvJ, ← ENNReal.ofReal_mul hL0.le,
      ← two_mul_ofReal_rpow_half _ _ ENNReal.toReal_nonneg (by positivity), ENNReal.ofReal_toReal hstop]
  rw [hRHS]
  refine le_of_forall_gt_imp_ge_of_dense fun r hr => ?_
  rcases eq_or_ne r ⊤ with rfl | hrtop
  · exact le_top
  have hr' : 2 * Real.sqrt (s.toReal * ((sSup I - sInf I) * (sSup J - sInf J))) < r.toReal :=
    (ENNReal.ofReal_lt_iff_lt_toReal (by positivity) hrtop).1 hr
  obtain ⟨δ, hδ, hδr, -⟩ := exists_pos_of_continuousAt
    (h := fun δ => 2 * Real.sqrt ((s.toReal + δ) * ((sSup I - sInf I + δ) * (sSup J - sInf J + δ))) + δ)
    (by fun_prop) (r := r.toReal) (by simpa using hr') (p := fun _ => True) (Eventually.of_forall fun _ => trivial)
  obtain ⟨c, hc1, hc2⟩ := exists_rat_btwn (show s.toReal < s.toReal + δ by linarith)
  obtain ⟨a0, ha01, ha02⟩ := exists_rat_btwn (show sInf I - δ / 2 < sInf I by linarith)
  obtain ⟨b0, hb01, hb02⟩ := exists_rat_btwn (show sSup I < sSup I + δ / 2 by linarith)
  obtain ⟨a1, ha11, ha12⟩ := exists_rat_btwn (show sInf J - δ / 2 < sInf J by linarith)
  obtain ⟨b1, hb11, hb12⟩ := exists_rat_btwn (show sSup J < sSup J + δ / 2 by linarith)
  obtain ⟨ε, hε1, hε2⟩ := exists_rat_btwn hδ
  have hc0 : (0 : ℝ) < c := lt_of_le_of_lt ENNReal.toReal_nonneg hc1
  have hev := hUω a0 a1 b0 b1 c ε (by linarith) (by linarith) hc0 hε1
  have hBsub : B ⊆ rect (pt a0 a1) (pt b0 b1) ∩ T c := by
    intro z hz
    refine ⟨?_, hfT c z ((hsf z hz).trans hc1.le)⟩
    have h0 := hIsub hz.1
    have h1 := hJsub hz.2
    simp only [rect, pt_zero, pt_one, Set.mem_setOf_eq]
    exact ⟨by linarith [h0.1], by linarith [h0.2], by linarith [h1.1], by linarith [h1.2]⟩
  have hA : 0 ≤ 2 * Real.sqrt (c * ((b0 - a0) * (b1 - a1))) + (ε : ℝ) := by positivity
  refine (limsup_div_sqrt_le hA (hev.mono fun n hn => (coe_longestChain_inter_mono hBsub).trans hn)).trans ?_
  rw [← ENNReal.ofReal_toReal hrtop]
  refine ENNReal.ofReal_le_ofReal (le_trans ?_ hδr.le)
  have hb0a0 : (b0 : ℝ) - a0 ≤ sSup I - sInf I + δ := by linarith
  have hb1a1 : (b1 : ℝ) - a1 ≤ sSup J - sInf J + δ := by linarith
  have hpos0 : (0 : ℝ) ≤ (b0 : ℝ) - a0 := by linarith
  have hpos1 : (0 : ℝ) ≤ (b1 : ℝ) - a1 := by linarith
  gcongr

/-- **Lower bound for one realization and one rectangle** (deterministic part of Proposition 3.1): if, for all
rational boxes `R ⊆ {f ≥ c}`, rational `c, ε > 0`, `ℓ(Y_n ∩ R) ≥ (2 √(c |R|) - ε) √n` for large `n`, then
`liminf_n n^{-1/2} ℓ(Y_n ∩ B) ≥ 2 (inf_B f)^{1/2} |B|^{1/2}` for every `B = I × J ∈ 𝓑`. -/
lemma prop31_lower_of_rational {f : Plane → ℝ} (hf0 : ∀ x, 0 ≤ f x) {Y : ℕ → Set Plane}
    (hLω : ∀ a0 a1 b0 b1 c ε : ℚ, (a0 : ℝ) < b0 → (a1 : ℝ) < b1 → (0 : ℝ) < c → (0 : ℝ) < ε →
      (∀ x ∈ rect (pt a0 a1) (pt b0 b1), (c : ℝ) ≤ f x) →
      ∀ᶠ n : ℕ in atTop, ENNReal.ofReal ((2 * Real.sqrt (c * ((b0 - a0) * (b1 - a1))) - ε) * Real.sqrt n) ≤
        (longestChain (Y n ∩ rect (pt a0 a1) (pt b0 b1)) : ℝ≥0∞))
    {I J : Set ℝ} (hIo : I.OrdConnected) (hJo : J.OrdConnected) (hIb : Bornology.IsBounded I)
    (hJb : Bornology.IsBounded J) :
    2 * (⨅ x ∈ {z : Plane | z 0 ∈ I ∧ z 1 ∈ J}, ENNReal.ofReal (f x)) ^ (1 / 2 : ℝ) *
        volume {z : Plane | z 0 ∈ I ∧ z 1 ∈ J} ^ (1 / 2 : ℝ) ≤
      liminf (fun n : ℕ => (longestChain (Y n ∩ {z : Plane | z 0 ∈ I ∧ z 1 ∈ J}) : ℝ≥0∞) /
        (n : ℝ≥0∞) ^ (1 / 2 : ℝ)) atTop := by
  set B := {z : Plane | z 0 ∈ I ∧ z 1 ∈ J} with hBdef
  have hvol : volume B = volume I * volume J := volume_coordBox hIo.measurableSet hJo.measurableSet
  rcases eq_or_ne (volume I * volume J) 0 with h0 | hpos
  · rw [hvol, h0, ENNReal.zero_rpow_of_pos (by norm_num), mul_zero]
    exact zero_le
  have hIpos : 0 < volume I := pos_iff_ne_zero.2 (left_ne_zero_of_mul hpos)
  have hJpos : 0 < volume J := pos_iff_ne_zero.2 (right_ne_zero_of_mul hpos)
  obtain ⟨hαβ0, -, hIoo, hvI⟩ := ordConnected_interval_facts hIo hIb hIpos
  obtain ⟨hαβ1, -, hJoo, hvJ⟩ := ordConnected_interval_facts hJo hJb hJpos
  have hL0 : 0 < sSup I - sInf I := sub_pos.2 hαβ0
  have hL1 : 0 < sSup J - sInf J := sub_pos.2 hαβ1
  obtain ⟨z0, hz0⟩ : B.Nonempty := nonempty_of_measure_ne_zero (by rw [hvol]; exact hpos)
  set m := ⨅ x ∈ B, ENNReal.ofReal (f x) with hm
  have hmtop : m ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (iInf₂_le (f := fun x (_ : x ∈ B) => ENNReal.ofReal (f x)) z0 hz0)
  have hmf : ∀ x ∈ B, m.toReal ≤ f x := fun x hx =>
    ENNReal.toReal_le_of_le_ofReal (hf0 x) (iInf₂_le (f := fun x (_ : x ∈ B) => ENNReal.ofReal (f x)) x hx)
  rcases eq_or_lt_of_le (ENNReal.toReal_nonneg : 0 ≤ m.toReal) with hm0 | hm0
  · have : m = 0 := by rw [← ENNReal.ofReal_toReal hmtop, ← hm0, ENNReal.ofReal_zero]
    rw [this, ENNReal.zero_rpow_of_pos (by norm_num), mul_zero, zero_mul]
    exact zero_le
  have hLHS : 2 * m ^ (1 / 2 : ℝ) * volume B ^ (1 / 2 : ℝ) =
      ENNReal.ofReal (2 * Real.sqrt (m.toReal * ((sSup I - sInf I) * (sSup J - sInf J)))) := by
    rw [hvol, hvI, hvJ, ← ENNReal.ofReal_mul hL0.le,
      ← two_mul_ofReal_rpow_half _ _ ENNReal.toReal_nonneg (by positivity), ENNReal.ofReal_toReal hmtop]
  rw [hLHS]
  refine le_of_forall_lt fun r hr => ?_
  have hrtop : r ≠ ⊤ := ne_top_of_lt hr
  have hr' : r.toReal < 2 * Real.sqrt (m.toReal * ((sSup I - sInf I) * (sSup J - sInf J))) :=
    ENNReal.toReal_lt_of_lt_ofReal hr
  obtain ⟨δ, hδ, hδr, hδm, hδ0, hδ1⟩ := exists_pos_of_continuousAt
    (h := fun δ => -(2 * Real.sqrt ((m.toReal - δ) * ((sSup I - sInf I - δ) * (sSup J - sInf J - δ))) - δ))
    (by fun_prop) (r := -r.toReal) (by simpa using hr')
    (p := fun δ => δ < m.toReal ∧ δ < sSup I - sInf I ∧ δ < sSup J - sInf J)
    ((eventually_lt_nhds hm0).and ((eventually_lt_nhds hL0).and (eventually_lt_nhds hL1)))
  obtain ⟨c, hc1, hc2⟩ := exists_rat_btwn (show m.toReal - δ < m.toReal by linarith)
  obtain ⟨a0, ha01, ha02⟩ := exists_rat_btwn (show sInf I < sInf I + δ / 2 by linarith)
  obtain ⟨b0, hb01, hb02⟩ := exists_rat_btwn (show sSup I - δ / 2 < sSup I by linarith)
  obtain ⟨a1, ha11, ha12⟩ := exists_rat_btwn (show sInf J < sInf J + δ / 2 by linarith)
  obtain ⟨b1, hb11, hb12⟩ := exists_rat_btwn (show sSup J - δ / 2 < sSup J by linarith)
  obtain ⟨ε, hε1, hε2⟩ := exists_rat_btwn hδ
  have hc0 : (0 : ℝ) < c := by linarith
  have hRsub : rect (pt a0 a1) (pt b0 b1) ⊆ B := by
    intro z hz
    simp only [rect, pt_zero, pt_one, Set.mem_setOf_eq] at hz
    exact ⟨hIoo ⟨by linarith, by linarith⟩, hJoo ⟨by linarith, by linarith⟩⟩
  have hev := hLω a0 a1 b0 b1 c ε (by linarith) (by linarith) hc0 hε1
    (fun x hx => hc2.le.trans (hmf x (hRsub hx)))
  refine lt_of_lt_of_le ?_ (le_liminf_div_sqrt (hev.mono fun n hn => hn.trans (coe_longestChain_inter_mono hRsub)))
  rw [← ENNReal.ofReal_toReal hrtop, ENNReal.ofReal_lt_ofReal_iff_of_nonneg ENNReal.toReal_nonneg]
  refine lt_of_lt_of_le (neg_lt_neg_iff.1 hδr) ?_
  have hb0a0 : sSup I - sInf I - δ ≤ (b0 : ℝ) - a0 := by linarith
  have hb1a1 : sSup J - sInf J - δ ≤ (b1 : ℝ) - a1 := by linarith
  have hp0 : 0 ≤ sSup I - sInf I - δ := by linarith
  have hp1 : 0 ≤ sSup J - sInf J - δ := by linarith
  have hpm : 0 ≤ m.toReal - δ := by linarith
  gcongr
  all_goals linarith

/-- **Degenerate rectangles** (deterministic part of Proposition 3.1): if no two distinct points of `Y_n` share a
coordinate, then a rectangle `B = I × J` with `|B| = 0` (a segment, a point or `∅`) meets `Y_n` in at most one point, so
`limsup_n n^{-1/2} ℓ(Y_n ∩ B) = 0`. -/
lemma prop31_degenerate_upper {f : Plane → ℝ} {Y : ℕ → Set Plane}
    (hNT : ∀ n, ∀ x ∈ Y n, ∀ y ∈ Y n, (x 0 = y 0 ∨ x 1 = y 1) → x = y)
    {I J : Set ℝ} (hIo : I.OrdConnected) (hJo : J.OrdConnected) (h0 : volume I * volume J = 0) :
    limsup (fun n : ℕ => (longestChain (Y n ∩ {z : Plane | z 0 ∈ I ∧ z 1 ∈ J}) : ℝ≥0∞) /
        (n : ℝ≥0∞) ^ (1 / 2 : ℝ)) atTop ≤
      2 * (⨆ x ∈ {z : Plane | z 0 ∈ I ∧ z 1 ∈ J}, ENNReal.ofReal (f x)) ^ (1 / 2 : ℝ) *
        volume {z : Plane | z 0 ∈ I ∧ z 1 ∈ J} ^ (1 / 2 : ℝ) := by
  rw [volume_coordBox hIo.measurableSet hJo.measurableSet, h0, ENNReal.zero_rpow_of_pos (by norm_num), mul_zero]
  have hsub : ∀ n, (Y n ∩ {z : Plane | z 0 ∈ I ∧ z 1 ∈ J}).Subsingleton := by
    intro n x hx y hy
    refine hNT n x hx.1 y hy.1 ?_
    rcases mul_eq_zero.1 h0 with hI | hJ
    · exact Or.inl (ordConnected_subsingleton_of_volume_eq_zero hIo hI hx.2.1 hy.2.1)
    · exact Or.inr (ordConnected_subsingleton_of_volume_eq_zero hJo hJ hx.2.2 hy.2.2)
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  rw [zero_add, ← ENNReal.ofReal_coe_nnreal]
  refine limsup_div_sqrt_le ε.coe_nonneg ?_
  have htend : Tendsto (fun n : ℕ => (ε : ℝ) * Real.sqrt n) atTop atTop :=
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop (by exact_mod_cast hε)
  filter_upwards [htend.eventually_ge_atTop 1] with n hn
  calc (longestChain (Y n ∩ {z : Plane | z 0 ∈ I ∧ z 1 ∈ J}) : ℝ≥0∞) ≤ 1 := by
        exact_mod_cast longestChain_le_one_of_subsingleton (hsub n)
    _ ≤ ENNReal.ofReal ((ε : ℝ) * Real.sqrt n) := by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hn

/-! ## Proposition 3.1 from its steps -/

/-- **Proposition 3.1** (`prop:longest-chain-convergence`), for an
arbitrary coupling of the `X_{nf}`, from the fixed-set almost-sure bounds and the no-ties step.

The single event of probability one is the intersection of countably many events: the upper bounds of
`Prop31FixedSetUpperStep` for the sets `R ∩ T_c` (`R` a box with rational corners, `c, ε > 0` rational,
`T_c = {g ≤ c} ∪ N₀ ⊇ {f ≤ c}` with `g` a measurable version of `f` and `N₀` a measurable null set), the lower bounds
of `Prop31FixedBoxLowerStep` for the rational boxes on which `f ≥ c` pointwise, and the absence of ties for every `n`.
On it, every `B ∈ 𝓑` is handled deterministically (`prop31_upper_of_rational`, `prop31_lower_of_rational`,
`prop31_degenerate_upper`). -/
theorem prop31_of_steps (hU : Prop31FixedSetUpperStep.{u}) (hL : Prop31FixedBoxLowerStep.{u})
    (hT : Prop31NoTiesStep.{u}) : Prop31LongestChainStmt.{u} := by
  intro f hf0 hfL Ω _ P _ X hX
  -- a measurable version `g` of `f`, and the measurable sets `T c ⊇ {f ≤ c}` on which `f ≤ c` a.e.
  have hfae : AEStronglyMeasurable f volume := by
    have h := (aestronglyMeasurable_iUnion_iff (μ := (volume : Measure Plane))
      (s := fun m : ℕ => Metric.closedBall (0 : Plane) m)).2
      fun m => (hfL _ (isCompact_closedBall 0 m)).aestronglyMeasurable
    rwa [Metric.iUnion_closedBall_nat, Measure.restrict_univ] at h
  set g := hfae.mk f
  have hg : Measurable g := hfae.stronglyMeasurable_mk.measurable
  have hfg : f =ᵐ[volume] g := hfae.ae_eq_mk
  set N0 := toMeasurable volume {x | f x ≠ g x}
  have hN0m : MeasurableSet N0 := measurableSet_toMeasurable _ _
  have hN0 : volume N0 = 0 := by rw [measure_toMeasurable]; exact hfg
  have hN0sub : ∀ x, x ∉ N0 → f x = g x := fun x hx => by
    by_contra h
    exact hx (subset_toMeasurable _ _ h)
  set T : ℝ → Set Plane := fun c => {x | g x ≤ c} ∪ N0 with hTdef
  have hTm : ∀ c, MeasurableSet (T c) := fun c => (measurableSet_le hg measurable_const).union hN0m
  have hfT : ∀ (c : ℝ) x, f x ≤ c → x ∈ T c := by
    intro c x hx
    by_cases hxN : x ∈ N0
    · exact Or.inr hxN
    · exact Or.inl (show g x ≤ c by rw [← hN0sub x hxN]; exact hx)
  have hTae : ∀ (c : ℝ) (S : Set Plane), MeasurableSet S → S ⊆ T c → ∀ᵐ x ∂volume.restrict S, f x ≤ c := by
    intro c S hS hST
    have h1 : ∀ᵐ x ∂volume.restrict S, x ∉ N0 := ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.1 hN0)
    filter_upwards [h1, ae_restrict_mem hS] with x hx hxS
    rcases hST hxS with hgx | hN
    · rw [hN0sub x hx]; exact hgx
    · exact absurd hN hx
  -- countably many upper events
  have hUp : ∀ᵐ ω ∂P, ∀ a0 a1 b0 b1 c ε : ℚ, (a0 : ℝ) < b0 → (a1 : ℝ) < b1 → (0 : ℝ) < c → (0 : ℝ) < ε →
      ∀ᶠ n : ℕ in atTop, (longestChain (X n ω ∩ (rect (pt a0 a1) (pt b0 b1) ∩ T c)) : ℝ≥0∞) ≤
        ENNReal.ofReal ((2 * Real.sqrt (c * ((b0 - a0) * (b1 - a1))) + ε) * Real.sqrt n) := by
    simp only [ae_all_iff, eventually_imp_distrib_left]
    intro a0 a1 b0 b1 c ε h0 h1 hc hε
    have hS : MeasurableSet (rect (pt a0 a1) (pt b0 b1) ∩ T c) :=
      (isClosed_rect _ _).measurableSet.inter (hTm c)
    simpa only [pt_zero, pt_one] using hU f hf0 hfL Ω P X hX (pt a0 a1) (pt b0 b1) c ε (by simpa using h0)
      (by simpa using h1) hc hε _ hS Set.inter_subset_left (hTae c _ hS Set.inter_subset_right)
  -- countably many lower events
  have hLo : ∀ᵐ ω ∂P, ∀ a0 a1 b0 b1 c ε : ℚ, (a0 : ℝ) < b0 → (a1 : ℝ) < b1 → (0 : ℝ) < c → (0 : ℝ) < ε →
      (∀ x ∈ rect (pt a0 a1) (pt b0 b1), (c : ℝ) ≤ f x) →
      ∀ᶠ n : ℕ in atTop, ENNReal.ofReal ((2 * Real.sqrt (c * ((b0 - a0) * (b1 - a1))) - ε) * Real.sqrt n) ≤
        (longestChain (X n ω ∩ rect (pt a0 a1) (pt b0 b1)) : ℝ≥0∞) := by
    simp only [ae_all_iff, eventually_imp_distrib_left]
    intro a0 a1 b0 b1 c ε h0 h1 hc hε hcf
    simpa only [pt_zero, pt_one] using hL f hf0 hfL Ω P X hX (pt a0 a1) (pt b0 b1) c ε (by simpa using h0)
      (by simpa using h1) hc hε hcf
  -- no ties, for every `n`
  have hNT : ∀ᵐ ω ∂P, ∀ n : ℕ, ∀ x ∈ X n ω, ∀ y ∈ X n ω, (x 0 = y 0 ∨ x 1 = y 1) → x = y := by
    rw [ae_all_iff]
    intro n
    refine hT Ω P (X n) _ (hX n) fun K hK => ?_
    have hM := (hfL K hK).eLpNorm_lt_top
    refine ⟨(n : ℝ) * (eLpNorm f ⊤ (volume.restrict K)).toReal, fun A hA hAK => ?_⟩
    have hbd : ∀ᵐ x ∂volume.restrict K, f x ≤ (eLpNorm f ⊤ (volume.restrict K)).toReal := by
      filter_upwards [ae_le_eLpNormEssSup (f := f) (μ := volume.restrict K)] with x hx
      rw [← eLpNorm_exponent_top, Real.enorm_eq_ofReal_abs] at hx
      exact (le_abs_self _).trans ((ENNReal.ofReal_le_iff_le_toReal hM.ne).1 hx)
    simp only [poissonIntensity, Measure.restrict_univ]
    rw [withDensity_apply _ hA, ← setLIntegral_const]
    refine lintegral_mono_ae ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hAK hbd] with x hx
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg _))
  filter_upwards [hUp, hLo, hNT] with ω hUω hLω hNTω
  intro B hB
  obtain ⟨I, J, hIo, hJo, hIb, hJb, rfl⟩ := hB
  refine ⟨?_, prop31_lower_of_rational hf0 (Y := fun n => X n ω) hLω hIo hJo hIb hJb⟩
  rcases eq_or_ne (volume I * volume J) 0 with h0 | hpos
  · exact prop31_degenerate_upper (Y := fun n => X n ω) hNTω hIo hJo h0
  · exact prop31_upper_of_rational hfT (Y := fun n => X n ω) hUω hIo hJo hIb hJb hpos

end ParetoPeeling
