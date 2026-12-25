import ParetoPeeling.Proofs.Sec3.LongestChain

/-! # Kingman's existence theorem for a locally finite, non-atomic mean measure on `ℝ²`

Kingman's existence theorem (J. F. C. Kingman, *Poisson processes*, 1993, Section 2.5) for a non-atomic measure `μ`
on `ℝ²` that is finite on compact sets (in particular σ-finite): there is a Poisson point process of mean measure `μ`
(`IsPoissonPointProcess`).

**Route.** Independent Poisson processes `X_k` of the finite, non-atomic mean measures `μ|_{A_k}` on the annuli
`A_k = {k ≤ ‖z‖ < k + 1}` (`annulus`, `ParetoPeeling.Proofs.Sec3.LongestChain`), from the finite case
(`poissonExistence`, `ParetoPeeling.Proofs.Sec1.Realization`), on the product space `∏ₖ Ωₖ` (`Measure.infinitePi`);
the process is `Y = ⋃ₖ (X_k ∩ A_k)`. On pairwise disjoint `B_1, …, B_m` of finite mean measure the count vector of `Y`
is the increasing limit of the partial sums of the independent count vectors of the `X_k ∩ A_k`, and has the product
Poisson law of means `μ(B_i) = Σₖ μ(B_i ∩ A_k)` (`hasLaw_iSup_sum`). This is the construction of
`exists_isPoissonPointProcess_const` (the case `μ = t · Lebesgue`) with `μ` in place of `t · Lebesgue`; the annuli
replace the unit boxes `[i, i + 1) × [j, j + 1)` of that construction (any countable partition of `ℝ²` into bounded
Borel sets works, and the annulus lemmas already exist).
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace ParetoPeeling

/-- **Existence of a Poisson point process with a locally finite, non-atomic mean measure on `ℝ²`** (Kingman's
existence theorem [Kin93, §2.5]): for `μ` finite on compact sets with `μ {x} = 0` for every `x`, there is a Poisson
point process of mean measure `μ`, from the finite case `poissonExistence`. -/
theorem exists_isPoissonPointProcess_of_locallyFinite (μ : Measure Plane) [IsFiniteMeasureOnCompacts μ]
    (hna : ∀ x : Plane, μ {x} = 0) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P) (Y : Ω → Set Plane),
      IsPoissonPointProcess P Y μ := by
  set μk : ℕ → Measure Plane := fun k => μ.restrict (annulus k) with hμkdef
  have hμk : ∀ k A, MeasurableSet A → μk k A = μ (A ∩ annulus k) := fun k A hA => Measure.restrict_apply hA
  have hfin : ∀ k, IsFiniteMeasure (μk k) := fun k => ⟨by
    rw [hμk k _ MeasurableSet.univ, Set.univ_inter]
    exact (measure_mono fun z (hz : z ∈ annulus k) =>
      (mem_closedBall_zero_iff.2 hz.2.le : z ∈ Metric.closedBall (0 : Plane) (k + 1))).trans_lt
      (isCompact_closedBall _ _).measure_lt_top⟩
  have hnak : ∀ k (x : Plane), μk k {x} = 0 := fun k x => by
    rw [hμk k _ (measurableSet_singleton x)]
    exact measure_mono_null Set.inter_subset_left (hna x)
  choose Ωk mΩk Pk hPk Xk hXk using fun k => poissonExistence (μk k) (hfin k) (hnak k)
  set Q : Measure (Π k, Ωk k) := Measure.infinitePi Pk with hQ
  set Y : (Π k, Ωk k) → Set Plane := fun ω => ⋃ k, (Xk k (ω k) ∩ annulus k) with hY
  have key : ∀ (m : ℕ) (B : Fin m → Set Plane), (∀ i, MeasurableSet (B i)) → (∀ i, μ (B i) < ⊤) →
      Pairwise (Function.onFun Disjoint B) →
      (∀ i, Measurable fun ω => (Y ω ∩ B i).encard) ∧
        HasLaw (fun ω i => (Y ω ∩ B i).encard) (poissonCountLaw fun i => (μ (B i)).toNNReal) Q := by
    intro m B hB hμB hd
    set V : ℕ → (Π k, Ωk k) → (Fin m → ℕ∞) := fun k ω i => (Xk k (ω k) ∩ (B i ∩ annulus k)).encard
      with hVdef
    have hcount : ∀ ω i, (Y ω ∩ B i).encard = ⨆ K, ∑ k ∈ Finset.range (K + 1), V k ω i := by
      intro ω i
      have hU : Y ω ∩ B i = ⋃ K, ⋃ k ∈ Finset.range (K + 1), (Xk k (ω k) ∩ (B i ∩ annulus k)) := by
        ext z
        simp only [hY, Set.mem_inter_iff, Set.mem_iUnion, Finset.mem_range, exists_prop]
        constructor
        · rintro ⟨⟨k, hz, hzA⟩, hzB⟩
          exact ⟨k, k, by omega, hz, hzB, hzA⟩
        · rintro ⟨K, k, -, hz, hzB, hzA⟩
          exact ⟨⟨k, hz, hzA⟩, hzB⟩
      rw [hU, encard_iUnion_of_monotone]
      · congr 1
        funext K
        exact encard_biUnion_range (fun _ _ hkk' => Set.disjoint_left.2 fun _ h1 h2 =>
          hkk' (eq_of_mem_annulus h1.2.2 h2.2.2)) (K + 1)
      · intro K K' hKK' z hz
        simp only [Set.mem_iUnion, Finset.mem_range, exists_prop] at hz ⊢
        obtain ⟨k, hk, hz⟩ := hz
        exact ⟨k, by omega, hz⟩
    have hμkfin : ∀ k i, μk k (B i ∩ annulus k) < ⊤ := fun k i => measure_lt_top _ _
    have hgm : ∀ k, Measurable fun (ωk : Ωk k) (i : Fin m) => (Xk k ωk ∩ (B i ∩ annulus k)).encard :=
      fun k => measurable_pi_lambda _ fun i =>
        (hXk k).measurable_encard_inter _ ((hB i).inter (measurableSet_annulus k)) (hμkfin k i)
    have hVm : ∀ k, Measurable (V k) := fun k => (hgm k).comp (measurable_pi_apply k)
    have hind : iIndepFun V Q := iIndepFun_infinitePi hgm
    set ρ : ℕ → Fin m → ℝ≥0 := fun k i => (μk k (B i ∩ annulus k)).toNNReal with hρ
    have hlaw : ∀ k, HasLaw (V k) (poissonCountLaw (ρ k)) Q := by
      intro k
      have h1 := (hXk k).map_counts (fun i => B i ∩ annulus k) (fun i => (hB i).inter (measurableSet_annulus k))
        (hμkfin k) (fun i j hij => Set.disjoint_of_subset Set.inter_subset_left Set.inter_subset_left (hd hij))
      exact HasLaw.comp ⟨(hgm k).aemeasurable, h1⟩
        ⟨(measurable_pi_apply k).aemeasurable, (measurePreserving_eval_infinitePi Pk k).map_eq⟩
    have hsumE : ∀ i, ∑' k, μk k (B i ∩ annulus k) = μ (B i) := by
      intro i
      have hmeas : ∀ k, MeasurableSet (B i ∩ annulus k) := fun k => (hB i).inter (measurableSet_annulus k)
      simp_rw [hμk _ _ (hmeas _), Set.inter_assoc, Set.inter_self]
      rw [← measure_iUnion (pairwise_disjoint_inter_annulus (B i)) hmeas, ← Set.inter_iUnion]
      congr 1
      ext z
      simp only [Set.mem_inter_iff, Set.mem_iUnion, and_iff_left_iff_imp]
      exact fun _ => ⟨⌊‖z‖⌋₊, Nat.floor_le (norm_nonneg z), Nat.lt_floor_add_one _⟩
    have hsum : ∀ i, Summable fun k => ρ k i := fun i =>
      ENNReal.summable_toNNReal_of_tsum_ne_top (by rw [hsumE i]; exact (hμB i).ne)
    have htsum : ∀ i, ∑' k, ρ k i = (μ (B i)).toNNReal := fun i => by
      rw [hρ, ← ENNReal.tsum_toNNReal_eq (fun k => measure_ne_top _ _), hsumE i]
    have hW := hasLaw_iSup_sum hVm hind hlaw hsum
    have hfun : (fun ω i => (Y ω ∩ B i).encard) = fun ω i => ⨆ K, ∑ k ∈ Finset.range (K + 1), V k ω i := by
      funext ω i
      exact hcount ω i
    refine ⟨fun i => ?_, ?_⟩
    · simp_rw [hcount]
      exact Measurable.iSup fun K => Finset.measurable_sum _ fun k _ => (measurable_pi_apply i).comp (hVm k)
    · rw [hfun]
      convert hW using 2
      funext i
      exact (htsum i).symm
  have hmarg : ∀ B, MeasurableSet B → μ B < ⊤ →
      HasLaw (fun ω => (Y ω ∩ B).encard) ((poissonMeasure (μ B).toNNReal).map ((↑) : ℕ → ℕ∞)) Q := by
    intro B hB hμB
    have h := (key 1 (fun _ => B) (fun _ => hB) (fun _ => hμB) fun i j hij => absurd (Subsingleton.elim i j) hij).2
    refine HasLaw.comp ?_ h (Y := fun n : Fin 1 → ℕ∞ => n 0)
    refine ⟨(measurable_pi_apply 0).aemeasurable, ?_⟩
    unfold poissonCountLaw
    rw [Measure.pi_map_eval]
    simp
  refine ⟨Π k, Ωk k, inferInstance, Q, inferInstance, Y, ⟨fun B hB hμB => ?_, hmarg, fun k B hB hμB hd => ?_⟩⟩
  · exact (key 1 (fun _ => B) (fun _ => hB) (fun _ => hμB) fun i j hij => absurd (Subsingleton.elim i j) hij).1 0
  · have h := key k B hB hμB hd
    rw [iIndepFun_iff_map_fun_eq_pi_map fun i => (h.1 i).aemeasurable, h.2.map_eq]
    unfold poissonCountLaw
    congr 1
    funext i
    exact (hmarg (B i) (hB i) (hμB i)).map_eq.symm

end ParetoPeeling
