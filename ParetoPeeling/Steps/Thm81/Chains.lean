import ParetoPeeling.Statements.Thm81Replacement
import Mathlib.Order.Height

/-! Deterministic longest-chain estimates for cone intervals. -/

open Set MeasureTheory ProbabilityTheory
open scoped ENNReal Topology

namespace ParetoPeeling.HigherDim

/-- Every coordinate is bounded by the separate supremum norm. -/
theorem abs_coordinate_le_linfNorm {d : ℕ} (x : Space d) (k : Fin d) :
    |x k| ≤ linfNorm x := by
  simpa [linfNorm, Real.norm_eq_abs] using norm_le_pi_norm (WithLp.ofLp x) k

/-- The signed cones are closed under vector addition. -/
theorem linfCone_add_mem {d : ℕ} (k : Fin d) (s : Bool) {x y : Space d}
    (hx : x ∈ linfCone k s) (hy : y ∈ linfCone k s) :
    x + y ∈ linfCone k s := by
  have hnorm : linfNorm (x + y) ≤ linfNorm x + linfNorm y := by
    simpa [linfNorm] using norm_add_le (WithLp.ofLp x) (WithLp.ofLp y)
  have hcoord := abs_coordinate_le_linfNorm (x + y) k
  change (if s then x k else -x k) = linfNorm x at hx
  change (if s then y k else -y k) = linfNorm y at hy
  change (if s then (x + y) k else -(x + y) k) = linfNorm (x + y)
  cases s <;> simp only [Bool.false_eq_true, ↓reduceIte, PiLp.add_apply] at *
  · have h := neg_le_abs ((x + y) k)
    simp only [PiLp.add_apply] at hcoord h
    linarith
  · have h := le_abs_self ((x + y) k)
    simp only [PiLp.add_apply] at hcoord h
    linarith

/-- The signed cones contain no nonzero vector together with its negative. -/
theorem linfCone_pointed {d : ℕ} (k : Fin d) (s : Bool) (x : Space d)
    (hx : x ∈ linfCone k s) (hneg : -x ∈ linfCone k s) : x = 0 := by
  have hn : linfNorm (-x) = linfNorm x := by simp [linfNorm]
  change (if s then x k else -x k) = linfNorm x at hx
  change (if s then (-x) k else -(-x) k) = linfNorm (-x) at hneg
  have hz : linfNorm x = 0 := by
    cases s <;> simp only [Bool.false_eq_true, ↓reduceIte, PiLp.neg_apply] at * <;> linarith
  have hf : WithLp.ofLp x = 0 := norm_eq_zero.mp hz
  simpa using hf

/-- A signed cone is closed in the Euclidean topology. -/
theorem isClosed_linfCone {d : ℕ} (k : Fin d) (s : Bool) : IsClosed (linfCone k s) := by
  have hc : Continuous (fun x : Space d => x k) := PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) k
  have hn : Continuous (linfNorm : Space d → ℝ) := (PiLp.continuous_ofLp _ _).norm
  change IsClosed {x : Space d | (if s then x k else -x k) = linfNorm x}
  apply isClosed_eq ?_ hn
  cases s
  · exact hc.neg
  · exact hc

/-- The cone interval is a closed set. -/
theorem isClosed_coneInterval_linf {d : ℕ} (k : Fin d) (s : Bool) (q : Space d) :
    IsClosed (coneInterval (linfCone k s) q) := by
  change IsClosed (linfCone k s ∩ (fun x : Space d => q - x) ⁻¹' linfCone k s)
  exact (isClosed_linfCone k s).inter
    ((isClosed_linfCone k s).preimage (continuous_const.sub continuous_id))

/-- Points in a signed cone interval have supremum norm at most that of its endpoint. -/
theorem linfNorm_le_of_mem_coneInterval {d : ℕ} (k : Fin d) (s : Bool) (q x : Space d)
    (hx : x ∈ coneInterval (linfCone k s) q) : linfNorm x ≤ linfNorm q := by
  have hq := abs_coordinate_le_linfNorm q k
  have hnonneg : 0 ≤ linfNorm (q - x) := norm_nonneg _
  rcases hx with ⟨hx, hqx⟩
  change (if s then x k else -x k) = linfNorm x at hx
  change (if s then (q - x) k else -(q - x) k) = linfNorm (q - x) at hqx
  cases s <;> simp only [Bool.false_eq_true, ↓reduceIte, PiLp.sub_apply] at *
  · have h := neg_le_abs (q k)
    linarith
  · have h := le_abs_self (q k)
    linarith

/-- Signed cone intervals are bounded. -/
theorem isBounded_coneInterval_linf {d : ℕ} (k : Fin d) (s : Bool) (q : Space d) :
    Bornology.IsBounded (coneInterval (linfCone k s) q) := by
  apply Bornology.isBounded_induced.mpr
  apply isBounded_iff_forall_norm_le.mpr
  refine ⟨linfNorm q, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  exact linfNorm_le_of_mem_coneInterval k s q x hx

theorem coneLongestChain_eq_chainHeight {d : ℕ} (K A : Set (Space d)) :
    coneLongestChain K A = A.chainHeight (ConeLE K) := by
  apply le_antisymm
  · refine iSup_le fun C => iSup_le fun hC => iSup_le fun hc => ?_
    exact Set.encard_le_chainHeight_of_isChain A C hC hc
  · refine iSup_le fun C => ?_
    exact le_iSup_of_le C.val (le_iSup_of_le C.property.1 (le_iSup_of_le C.property.2 le_rfl))

/-- Translating a cloud preserves its longest cone-chain length. -/
theorem coneLongestChain_translate {d : ℕ} (K A : Set (Space d)) (a : Space d) :
    coneLongestChain K ((fun x => a + x) '' A) = coneLongestChain K A := by
  let e : ConeLE K ↪r ConeLE K :=
    { toFun := fun x => a + x
      inj' := fun _ _ h => add_left_cancel h
      map_rel_iff' := by
        intro x y
        change (a + y) - (a + x) ∈ K ↔ y - x ∈ K
        rw [add_sub_add_left_eq_sub] }
  simp only [coneLongestChain_eq_chainHeight]
  exact Set.chainHeight_eq_of_relEmbedding A e

/-- The chain in a translated interval is the chain in the corresponding shifted cloud. -/
theorem coneLongestChain_translated_interval {d : ℕ} (K X : Set (Space d)) (q r : Space d) :
    coneLongestChain K (X ∩ {x | x - q ∈ coneInterval K r}) =
      coneLongestChain K ((fun x => q + x) ⁻¹' X ∩ coneInterval K r) := by
  have hset : X ∩ {x | x - q ∈ coneInterval K r} =
      (fun x => q + x) '' ((fun x => q + x) ⁻¹' X ∩ coneInterval K r) := by
    ext x
    constructor
    · intro hx
      refine ⟨x - q, ⟨?_, hx.2⟩, ?_⟩
      · have heq : q + (x - q) = x := by abel
        simpa only [mem_preimage, heq] using hx.1
      · abel
    · rintro ⟨y, hy, rfl⟩
      constructor
      · exact hy.1
      · simpa only [mem_setOf_eq, add_sub_cancel_left] using hy.2
  rw [hset, coneLongestChain_translate]

/-- Points in consecutive cone intervals are ordered across the common endpoint. -/
theorem coneInterval_precedes_translate {d : ℕ} (K : Set (Space d))
    (hadd : ∀ x ∈ K, ∀ y ∈ K, x + y ∈ K) (q r x y : Space d)
    (hx : x ∈ coneInterval K q) (hy : y - q ∈ coneInterval K r) :
    ConeLE K x y := by
  have h := hadd (q - x) hx.2 (y - q) hy.1
  change y - x ∈ K
  convert h using 1
  abel

/-- Consecutive intervals in a pointed cone meet only at their common endpoint. -/
theorem coneInterval_inter_translate_subset_singleton {d : ℕ} (K : Set (Space d))
    (hpointed : ∀ x : Space d, x ∈ K → -x ∈ K → x = 0) (q r : Space d) :
    coneInterval K q ∩ {x | x - q ∈ coneInterval K r} ⊆ {q} := by
  intro x hx
  have hneg : -(q - x) ∈ K := by simpa only [neg_sub] using hx.2.1
  have hzero := hpointed (q - x) hx.1.2 hneg
  simp only [Set.mem_singleton_iff]
  exact (sub_eq_zero.mp hzero).symm

/-- Each of two consecutive cone intervals is contained in their combined interval. -/
theorem coneInterval_consecutive_subset {d : ℕ} (K : Set (Space d))
    (hadd : ∀ x ∈ K, ∀ y ∈ K, x + y ∈ K) (q r : Space d)
    (hq : q ∈ K) (hr : r ∈ K) :
    coneInterval K q ∪ {x | x - q ∈ coneInterval K r} ⊆ coneInterval K (q + r) := by
  intro x hx
  rcases hx with hx | hx
  · refine ⟨hx.1, ?_⟩
    have h := hadd (q - x) hx.2 r hr
    convert h using 1
    abel
  · refine ⟨?_, ?_⟩
    · have h := hadd q hq (x - q) hx.1
      convert h using 1
      abel
    · convert hx.2 using 1
      abel

/-- Concatenating finite chains in disjoint, ordered regions gives a longer chain. -/
theorem coneLongestChain_union_lower_bound {d : ℕ} (K A B : Set (Space d))
    (hA : A.Finite) (hB : B.Finite) (hdisj : Disjoint A B)
    (horder : ∀ a ∈ A, ∀ b ∈ B, ConeLE K a b) :
    coneLongestChain K A + coneLongestChain K B ≤ coneLongestChain K (A ∪ B) := by
  simp only [coneLongestChain_eq_chainHeight]
  obtain ⟨C, hCA, hCsize, hCchain⟩ := Set.exists_eq_chainHeight_of_finite A (ConeLE K) hA
  obtain ⟨D, hDB, hDsize, hDchain⟩ := Set.exists_eq_chainHeight_of_finite B (ConeLE K) hB
  have hCD : Disjoint C D := hdisj.mono hCA hDB
  have hchain : IsChain (ConeLE K) (C ∪ D) := by
    rw [isChain_union]
    exact ⟨hCchain, hDchain, fun a ha b hb _ => Or.inl (horder a (hCA ha) b (hDB hb))⟩
  have hle := Set.encard_le_chainHeight_of_isChain (A ∪ B) (C ∪ D)
    (Set.union_subset_union hCA hDB) hchain
  rwa [Set.encard_union_eq hCD, hCsize, hDsize] at hle

/-- Chain lengths superadd over consecutive intervals when their common endpoint is absent. -/
theorem coneLongestChain_consecutive_lower_bound {d : ℕ} (K X : Set (Space d))
    (hadd : ∀ x ∈ K, ∀ y ∈ K, x + y ∈ K)
    (hpointed : ∀ x : Space d, x ∈ K → -x ∈ K → x = 0)
    (q r : Space d) (hq : q ∈ K) (hr : r ∈ K) (hmiss : q ∉ X)
    (hfinite : (X ∩ coneInterval K (q + r)).Finite) :
    coneLongestChain K (X ∩ coneInterval K q) +
      coneLongestChain K (X ∩ {x | x - q ∈ coneInterval K r}) ≤
      coneLongestChain K (X ∩ coneInterval K (q + r)) := by
  let A := X ∩ coneInterval K q
  let B := X ∩ {x | x - q ∈ coneInterval K r}
  have hsub : A ∪ B ⊆ X ∩ coneInterval K (q + r) := by
    intro x hx
    rcases hx with hx | hx
    · exact ⟨hx.1, coneInterval_consecutive_subset K hadd q r hq hr (Or.inl hx.2)⟩
    · exact ⟨hx.1, coneInterval_consecutive_subset K hadd q r hq hr (Or.inr hx.2)⟩
  have hdisj : Disjoint A B := by
    apply Set.disjoint_left.mpr
    intro x hx hy
    have heq : x = q := coneInterval_inter_translate_subset_singleton K hpointed q r ⟨hx.2, hy.2⟩
    exact hmiss (heq ▸ hx.1)
  have hA : A.Finite := hfinite.subset (Set.Subset.trans (Set.subset_union_left) hsub)
  have hB : B.Finite := hfinite.subset (Set.Subset.trans (Set.subset_union_right) hsub)
  have horder : ∀ a ∈ A, ∀ b ∈ B, ConeLE K a b := by
    intro a ha b hb
    exact coneInterval_precedes_translate K hadd q r a b ha.2 hb.2
  exact (coneLongestChain_union_lower_bound K A B hA hB hdisj horder).trans (by
    simp only [coneLongestChain_eq_chainHeight]
    exact Set.chainHeight_mono (ConeLE K) _ _ hsub)

/-- A Poisson cloud almost surely avoids every measurable set of zero intensity. -/
theorem poisson_ae_avoids_null {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → Set (Space d)} {μ : Measure (Space d)}
    (h : IsPoissonPointProcess P X μ) {B : Set (Space d)}
    (hB : MeasurableSet B) (hμ : μ B = 0) :
    ∀ᵐ ω ∂P, X ω ∩ B = ∅ := by
  have hlaw := h.hasLaw_encard_inter B hB (by simp [hμ])
  have hz : P {ω | (X ω ∩ B).encard ≠ 0} = 0 := by
    rw [hlaw.measure_eq (p := fun n : ℕ∞ => n ≠ 0) (MeasurableSet.of_discrete),
      Measure.map_apply (Measurable.of_discrete) (MeasurableSet.of_discrete)]
    simp [hμ, ParetoPeeling.IsPoissonPointProcess.poissonMeasure_zero]
  rw [ae_iff]
  simpa [Set.encard_eq_zero] using hz

/-- Finite-intensity restrictions of a Poisson cloud are almost surely finite. -/
theorem poisson_ae_finite_inter {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → Set (Space d)} {μ : Measure (Space d)}
    (h : IsPoissonPointProcess P X μ) {B : Set (Space d)}
    (hB : MeasurableSet B) (hμ : μ B < ∞) : ∀ᵐ ω ∂P, (X ω ∩ B).Finite := by
  have hlaw := h.hasLaw_encard_inter B hB hμ
  have hz : P {ω | (X ω ∩ B).encard = ⊤} = 0 := by
    rw [hlaw.measure_eq (p := fun n : ℕ∞ => n = ⊤) (MeasurableSet.of_discrete),
      Measure.map_apply (Measurable.of_discrete) (MeasurableSet.of_discrete)]
    convert measure_empty (μ := poissonMeasure (μ B).toNNReal)
    ext n
    simp
  rw [ae_iff]
  simpa [Set.encard_eq_top_iff] using hz

/-- The deterministic concatenation estimate holds almost surely for Poisson clouds. -/
theorem poisson_ae_consecutive_chain_bound {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → Set (Space d)} {μ : Measure (Space d)}
    (h : IsPoissonPointProcess P X μ) (K : Set (Space d))
    (hadd : ∀ x ∈ K, ∀ y ∈ K, x + y ∈ K)
    (hpointed : ∀ x : Space d, x ∈ K → -x ∈ K → x = 0)
    (q r : Space d) (hq : q ∈ K) (hr : r ∈ K)
    (hnull : μ {q} = 0) (hB : MeasurableSet (coneInterval K (q + r)))
    (hfinite : μ (coneInterval K (q + r)) < ∞) :
    ∀ᵐ ω ∂P, coneLongestChain K (X ω ∩ coneInterval K q) +
      coneLongestChain K (X ω ∩ {x | x - q ∈ coneInterval K r}) ≤
      coneLongestChain K (X ω ∩ coneInterval K (q + r)) := by
  filter_upwards [poisson_ae_avoids_null h (measurableSet_singleton q) hnull,
    poisson_ae_finite_inter h hB hfinite] with ω hmiss hfin
  apply coneLongestChain_consecutive_lower_bound K (X ω) hadd hpointed q r hq hr ?_ hfin
  simpa using hmiss

/-- For unit intensity, the concatenation bound applies to every signed cone. -/
theorem poisson_ae_linf_consecutive_chain_bound {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → Set (Space d)}
    (h : IsPoissonPointProcess P X (volume : Measure (Space d)))
    (k : Fin d) (s : Bool) (q r : Space d)
    (hq : q ∈ linfCone k s) (hr : r ∈ linfCone k s) :
    ∀ᵐ ω ∂P, coneLongestChain (linfCone k s) (X ω ∩ coneInterval (linfCone k s) q) +
      coneLongestChain (linfCone k s) (X ω ∩ {x | x - q ∈ coneInterval (linfCone k s) r}) ≤
      coneLongestChain (linfCone k s) (X ω ∩ coneInterval (linfCone k s) (q + r)) := by
  letI : Nonempty (Fin d) := ⟨k⟩
  apply poisson_ae_consecutive_chain_bound h (linfCone k s) ?_ (linfCone_pointed k s)
    q r hq hr ?_ (isClosed_coneInterval_linf k s (q + r)).measurableSet
    (isBounded_coneInterval_linf k s (q + r)).measure_lt_top
  · exact fun _ hx _ hy => linfCone_add_mem k s hx hy
  · simp

/-- Natural-valued form of the almost-sure chain concatenation bound. -/
theorem poisson_ae_linf_consecutive_chain_toNat {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → Set (Space d)}
    (h : IsPoissonPointProcess P X (volume : Measure (Space d)))
    (k : Fin d) (s : Bool) (q r : Space d)
    (hq : q ∈ linfCone k s) (hr : r ∈ linfCone k s) :
    ∀ᵐ ω ∂P, (coneLongestChain (linfCone k s) (X ω ∩ coneInterval (linfCone k s) q)).toNat +
      (coneLongestChain (linfCone k s) (X ω ∩ {x | x - q ∈ coneInterval (linfCone k s) r})).toNat ≤
      (coneLongestChain (linfCone k s) (X ω ∩ coneInterval (linfCone k s) (q + r))).toNat := by
  filter_upwards [poisson_ae_linf_consecutive_chain_bound h k s q r hq hr,
    poisson_ae_finite_inter h (isClosed_coneInterval_linf k s (q + r)).measurableSet
      (isBounded_coneInterval_linf k s (q + r)).measure_lt_top] with ω hbound hfinite
  have htop : coneLongestChain (linfCone k s) (X ω ∩ coneInterval (linfCone k s) (q + r)) ≠ ⊤ := by
    rw [coneLongestChain_eq_chainHeight]
    exact Set.chainHeight_ne_top_of_finite _ _ hfinite
  have hsum : coneLongestChain (linfCone k s) (X ω ∩ coneInterval (linfCone k s) q) +
      coneLongestChain (linfCone k s) (X ω ∩ {x | x - q ∈ coneInterval (linfCone k s) r}) ≠ ⊤ :=
    ne_top_of_le_ne_top htop hbound
  have hleft := ne_top_of_le_ne_top hsum (le_self_add :
    coneLongestChain (linfCone k s) (X ω ∩ coneInterval (linfCone k s) q) ≤ _)
  have hright := ne_top_of_le_ne_top hsum (le_add_self :
    coneLongestChain (linfCone k s) (X ω ∩ {x | x - q ∈ coneInterval (linfCone k s) r}) ≤ _)
  have hnat := ENat.toNat_le_toNat hbound htop
  rwa [ENat.toNat_add hleft hright] at hnat

/-- Integrable chain lengths inherit the almost-sure concatenation inequality in expectation. -/
theorem poisson_linf_expected_chain_concatenation {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → Set (Space d)}
    (h : IsPoissonPointProcess P X (volume : Measure (Space d)))
    (k : Fin d) (s : Bool) (q r : Space d)
    (hq : q ∈ linfCone k s) (hr : r ∈ linfCone k s)
    (hleft : Integrable (fun ω => ((coneLongestChain (linfCone k s)
      (X ω ∩ coneInterval (linfCone k s) q)).toNat : ℝ)) P)
    (hright : Integrable (fun ω => ((coneLongestChain (linfCone k s)
      (X ω ∩ {x | x - q ∈ coneInterval (linfCone k s) r})).toNat : ℝ)) P)
    (hfull : Integrable (fun ω => ((coneLongestChain (linfCone k s)
      (X ω ∩ coneInterval (linfCone k s) (q + r))).toNat : ℝ)) P) :
    (∫ ω, ((coneLongestChain (linfCone k s)
      (X ω ∩ coneInterval (linfCone k s) q)).toNat : ℝ) ∂P) +
    (∫ ω, ((coneLongestChain (linfCone k s)
      (X ω ∩ {x | x - q ∈ coneInterval (linfCone k s) r})).toNat : ℝ) ∂P) ≤
    ∫ ω, ((coneLongestChain (linfCone k s)
      (X ω ∩ coneInterval (linfCone k s) (q + r))).toNat : ℝ) ∂P := by
  rw [← integral_add hleft hright]
  apply integral_mono_ae (hleft.add hright) hfull
  filter_upwards [poisson_ae_linf_consecutive_chain_toNat h k s q r hq hr] with ω hω
  simp only [Pi.add_apply]
  exact_mod_cast hω

end ParetoPeeling.HigherDim
