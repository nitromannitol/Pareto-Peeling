import ParetoPeeling.Steps.Thm81.PoissonFiniteExistence
import ParetoPeeling.Steps.Thm81.ExpectedShapeContinuity
import ParetoPeeling.Steps.Thm81.Reduction
import ParetoPeeling.Proofs.Sec3.LongestChain

/-! Existence of a homogeneous Poisson cloud by independent annular superposition. -/

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace ParetoPeeling.HigherDim

def dimAnnulus {d : ℕ} (k : ℕ) : Set (Space d) := {z | (k : ℝ) ≤ ‖z‖ ∧ ‖z‖ < k + 1}

lemma measurableSet_dimAnnulus {d : ℕ} (k : ℕ) : MeasurableSet (dimAnnulus (d := d) k) :=
  (measurableSet_le measurable_const measurable_norm).inter (measurableSet_lt measurable_norm measurable_const)

lemma eq_of_mem_dimAnnulus {d : ℕ} {z : Space d} {k k' : ℕ} (h : z ∈ dimAnnulus k) (h' : z ∈ dimAnnulus k') : k = k' := by
  have e1 : ⌊‖z‖⌋₊ = k := (Nat.floor_eq_iff (norm_nonneg z)).2 h
  have e2 : ⌊‖z‖⌋₊ = k' := (Nat.floor_eq_iff (norm_nonneg z)).2 h'
  rw [← e1, ← e2]

lemma volume_dimAnnulus_lt_top {d : ℕ} (k : ℕ) : volume (dimAnnulus (d := d) k) < ⊤ :=
  (measure_mono fun z (hz : z ∈ dimAnnulus k) =>
    (mem_closedBall_zero_iff.2 hz.2.le : z ∈ Metric.closedBall (0 : Space d) (k + 1))).trans_lt
    measure_closedBall_lt_top

lemma pairwise_disjoint_inter_dimAnnulus {d : ℕ} (S : Set (Space d)) :
    Pairwise (Function.onFun Disjoint fun k => S ∩ dimAnnulus k) := fun _ _ hkk' =>
  Set.disjoint_left.2 fun _ h1 h2 => hkk' (eq_of_mem_dimAnnulus h1.2 h2.2)

lemma IsPoissonPointProcess.map_counts {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Y : Ω → Set (Space d)}
    {μ : Measure (Space d)} (h : IsPoissonPointProcess P Y μ) [IsProbabilityMeasure P] {K : ℕ} (B : Fin K → Set (Space d))
    (hB : ∀ c, MeasurableSet (B c)) (hμ : ∀ c, μ (B c) < ⊤) (hd : Pairwise (Function.onFun Disjoint B)) :
    P.map (fun ω c => (Y ω ∩ B c).encard) = poissonCountLaw (fun c => (μ (B c)).toNNReal) := by
  rw [(iIndepFun_iff_map_fun_eq_pi_map fun c => (h.measurable_encard_inter _ (hB c) (hμ c)).aemeasurable).1
    (h.iIndepFun_encard_inter K B hB hμ hd)]
  unfold poissonCountLaw
  congr 1
  funext c
  exact (h.hasLaw_encard_inter _ (hB c) (hμ c)).map_eq


/-- A unit-intensity Poisson cloud exists in every positive dimension. -/
theorem exists_poisson_volume {d : ℕ} (j : Fin d) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (Y : Ω → Set (Space d)), IsPoissonPointProcess P Y volume := by
  letI : Nonempty (Fin d) := ⟨j⟩
  set μ : Measure (Space d) := volume
  set μk : ℕ → Measure (Space d) := fun k => volume.restrict (dimAnnulus k)
  have hμk : ∀ k A, MeasurableSet A → μk k A = volume (A ∩ dimAnnulus k) := by
    intro k A hA
    exact Measure.restrict_apply hA
  have hfin : ∀ k, IsFiniteMeasure (μk k) := fun k => ⟨by
    rw [hμk k _ MeasurableSet.univ, Set.univ_inter]
    exact volume_dimAnnulus_lt_top k⟩
  have hna : ∀ k x, μk k {x} = 0 := fun k x =>
    le_zero_iff.mp (((Measure.restrict_le_self : μk k ≤ volume) {x}).trans_eq (measure_singleton x))
  choose Ωk mΩk Pk hPk Xk hXk using fun k =>
    @exists_poisson_finite d j (μk k) (hfin k) (hna k)
  set Q : Measure (Π k, Ωk k) := Measure.infinitePi Pk with hQ
  set Y : (Π k, Ωk k) → Set (Space d) := fun ω => ⋃ k, (Xk k (ω k) ∩ dimAnnulus k) with hY
  have key : ∀ (m : ℕ) (B : Fin m → Set (Space d)), (∀ i, MeasurableSet (B i)) → (∀ i, μ (B i) < ⊤) →
      Pairwise (Function.onFun Disjoint B) →
      (∀ i, Measurable fun ω => (Y ω ∩ B i).encard) ∧
        HasLaw (fun ω i => (Y ω ∩ B i).encard) (poissonCountLaw fun i => (μ (B i)).toNNReal) Q := by
    intro m B hB hμB hd
    set V : ℕ → (Π k, Ωk k) → (Fin m → ℕ∞) := fun k ω i => (Xk k (ω k) ∩ (B i ∩ dimAnnulus k)).encard
      with hVdef
    have hcount : ∀ ω i, (Y ω ∩ B i).encard = ⨆ K, ∑ k ∈ Finset.range (K + 1), V k ω i := by
      intro ω i
      have hU : Y ω ∩ B i = ⋃ K, ⋃ k ∈ Finset.range (K + 1), (Xk k (ω k) ∩ (B i ∩ dimAnnulus k)) := by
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
          hkk' (eq_of_mem_dimAnnulus h1.2.2 h2.2.2)) (K + 1)
      · intro K K' hKK' z hz
        simp only [Set.mem_iUnion, Finset.mem_range, exists_prop] at hz ⊢
        obtain ⟨k, hk, hz⟩ := hz
        exact ⟨k, by omega, hz⟩
    have hμkfin : ∀ k i, μk k (B i ∩ dimAnnulus k) < ⊤ := fun k i => measure_lt_top _ _
    have hgm : ∀ k, Measurable fun (ωk : Ωk k) (i : Fin m) => (Xk k ωk ∩ (B i ∩ dimAnnulus k)).encard :=
      fun k => measurable_pi_lambda _ fun i =>
        (hXk k).measurable_encard_inter _ ((hB i).inter (measurableSet_dimAnnulus k)) (hμkfin k i)
    have hVm : ∀ k, Measurable (V k) := fun k => (hgm k).comp (measurable_pi_apply k)
    have hind : iIndepFun V Q := iIndepFun_infinitePi hgm
    set ρ : ℕ → Fin m → ℝ≥0 := fun k i => (μk k (B i ∩ dimAnnulus k)).toNNReal with hρ
    have hlaw : ∀ k, HasLaw (V k) (poissonCountLaw (ρ k)) Q := by
      intro k
      have h1 := (hXk k).map_counts (fun i => B i ∩ dimAnnulus k) (fun i => (hB i).inter (measurableSet_dimAnnulus k))
        (hμkfin k) (fun i j hij => Set.disjoint_of_subset Set.inter_subset_left Set.inter_subset_left (hd hij))
      exact HasLaw.comp ⟨(hgm k).aemeasurable, h1⟩
        ⟨(measurable_pi_apply k).aemeasurable, (measurePreserving_eval_infinitePi Pk k).map_eq⟩
    have hsumE : ∀ i, ∑' k, μk k (B i ∩ dimAnnulus k) = μ (B i) := by
      intro i
      have hmeas : ∀ k, MeasurableSet (B i ∩ dimAnnulus k) := fun k => (hB i).inter (measurableSet_dimAnnulus k)
      simp_rw [hμk _ _ (hmeas _), Set.inter_assoc, Set.inter_self]
      rw [← measure_iUnion (pairwise_disjoint_inter_dimAnnulus (B i)) hmeas,
        ← Set.inter_iUnion]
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

/-- The normalized signed-cone shapes exist in every dimension at least two. -/
theorem thm81ShapeStep_holds : Thm81ShapeStep := by
  intro d hd
  let j : Fin d := ⟨0, by omega⟩
  obtain ⟨Ω, hΩ, P, hP, X, hX⟩ := exists_poisson_volume j
  letI : MeasurableSpace Ω := hΩ
  letI : IsProbabilityMeasure P := hP
  exact ⟨fun ks => expectedConeShape ks.1 ks.2 hX, hasNormalizedConeShapes_of_poisson_cloud hX⟩

end ParetoPeeling.HigherDim
