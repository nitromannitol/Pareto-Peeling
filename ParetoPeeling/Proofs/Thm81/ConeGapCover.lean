import ParetoPeeling.Statements.Thm81Replacement

/-! # Theorem 8.1, cone-gap sub-step (a): cap covers and chain decomposition

Deterministic convex geometry for the proof of the cone-gap lemma.
Let `K` be a closed cone (closed under addition and nonnegative scaling, containing `0`) and let
`p` be strictly positive on `K \ {0}`.

* `coneGap_cover`: the cap `{q ∈ K : ⟪p, q⟫ ≤ s}` is covered by finitely many cone intervals
  `[0, q']_K` with `q' ∈ int K` and `⟪p, q'⟫ ≤ s + θ`.
* `coneGap_chain_le_sup`: a chain of a finite set lies in one translate of one of these intervals,
  so its length is at most the largest longest-chain length over the family. -/

open Set Filter
open scoped InnerProductSpace Topology

namespace ParetoPeeling.HigherDim

variable {d : ℕ}

/-- A strictly positive functional on a closed cone is bounded below by a multiple of the norm. -/
theorem coneGap_uniform_lower {K : Set (Space d)} (hK : IsClosed K)
    (hKs : ∀ q ∈ K, ∀ t : ℝ, 0 ≤ t → t • q ∈ K) {p : Space d}
    (hp : ∀ q ∈ K, q ≠ 0 → 0 < ⟪p, q⟫_ℝ) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ q ∈ K, γ * ‖q‖ ≤ ⟪p, q⟫_ℝ := by
  have hunit : ∀ q ∈ K, q ≠ 0 → ‖q‖⁻¹ • q ∈ K ∩ Metric.sphere (0 : Space d) 1 := by
    intro q hq hq0
    refine ⟨hKs q hq _ (inv_nonneg.mpr (norm_nonneg q)), ?_⟩
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hq0)]
  have hS : IsCompact (K ∩ Metric.sphere (0 : Space d) 1) :=
    (isCompact_sphere (0 : Space d) 1).inter_left hK
  rcases (K ∩ Metric.sphere (0 : Space d) 1).eq_empty_or_nonempty with hempty | hne
  · refine ⟨1, one_pos, fun q hq => ?_⟩
    by_cases hq0 : q = 0
    · simp [hq0]
    · have hmem := hunit q hq hq0
      simp [hempty] at hmem
  · have hcont : Continuous fun q : Space d => ⟪p, q⟫_ℝ := by fun_prop
    obtain ⟨q₀, hq₀, hmin⟩ := hS.exists_isMinOn hne hcont.continuousOn
    have hq₀0 : q₀ ≠ 0 := by
      rintro rfl
      have h := hq₀.2
      rw [Metric.mem_sphere, dist_zero_right, norm_zero] at h
      exact zero_ne_one h
    refine ⟨⟪p, q₀⟫_ℝ, hp q₀ hq₀.1 hq₀0, fun q hq => ?_⟩
    by_cases hq0 : q = 0
    · simp [hq0]
    · have hmem := hunit q hq hq0
      have hle : ⟪p, q₀⟫_ℝ ≤ ⟪p, ‖q‖⁻¹ • q⟫_ℝ := isMinOn_iff.1 hmin _ hmem
      rw [real_inner_smul_right] at hle
      have hqpos : 0 < ‖q‖ := norm_pos_iff.mpr hq0
      have h2 := mul_le_mul_of_nonneg_right hle hqpos.le
      have h3 : ‖q‖⁻¹ * ⟪p, q⟫_ℝ * ‖q‖ = ⟪p, q⟫_ℝ := by
        field_simp
      linarith

/-- The cap `{q ∈ K : ⟪p, q⟫ ≤ s}` of a closed cone is compact under a uniform lower bound. -/
theorem coneGap_cap_isCompact {K : Set (Space d)} (hK : IsClosed K) {p : Space d} {γ : ℝ}
    (hγ : 0 < γ) (hlow : ∀ q ∈ K, γ * ‖q‖ ≤ ⟪p, q⟫_ℝ) (s : ℝ) :
    IsCompact {q : Space d | q ∈ K ∧ ⟪p, q⟫_ℝ ≤ s} := by
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · have hc : Continuous fun q : Space d => ⟪p, q⟫_ℝ := by fun_prop
    exact hK.inter (isClosed_le hc continuous_const)
  · rw [Metric.isBounded_iff_subset_closedBall (0 : Space d)]
    refine ⟨s / γ, fun q hq => ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right, le_div_iff₀ hγ]
    have h2 : γ * ‖q‖ ≤ s := (hlow q hq.1).trans hq.2
    linarith [mul_comm γ ‖q‖]

/-- A vector `M • e + v` with `‖v‖ < M * ρ` lies in the cone, when the ball of radius `ρ` about `e`
lies in the cone. -/
theorem coneGap_smul_add_mem {K : Set (Space d)}
    (hKs : ∀ q ∈ K, ∀ t : ℝ, 0 ≤ t → t • q ∈ K) {e : Space d} {ρ : ℝ}
    (hball : Metric.ball e ρ ⊆ K) {M : ℝ} (hM : 0 < M) {v : Space d} (hv : ‖v‖ < M * ρ) :
    M • e + v ∈ K := by
  have hw : e + M⁻¹ • v ∈ K := by
    apply hball
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hM), inv_mul_lt_iff₀ hM]
    exact hv
  have hmul := hKs _ hw M hM.le
  rwa [smul_add, smul_smul, mul_inv_cancel₀ hM.ne', one_smul] at hmul

/-- A point `c + M • e` with `c` in the cone lies in the interior of the cone. -/
theorem coneGap_add_smul_mem_interior {K : Set (Space d)}
    (hKs : ∀ q ∈ K, ∀ t : ℝ, 0 ≤ t → t • q ∈ K)
    (hKa : ∀ q ∈ K, ∀ q' ∈ K, q + q' ∈ K)
    {e : Space d} {ρ : ℝ} (hρ : 0 < ρ) (hball : Metric.ball e ρ ⊆ K) {M : ℝ} (hM : 0 < M)
    {c : Space d} (hc : c ∈ K) : c + M • e ∈ interior K := by
  rw [mem_interior_iff_mem_nhds]
  apply Filter.mem_of_superset (Metric.ball_mem_nhds (c + M • e) (mul_pos hM hρ))
  intro y hy
  rw [Metric.mem_ball, dist_eq_norm] at hy
  have hmem := coneGap_smul_add_mem hKs hball hM hy
  have hy' : c + (M • e + (y - (c + M • e))) = y := by abel
  have := hKa c hc _ hmem
  rwa [hy'] at this

/-- Finite cover of a cap by cone intervals with interior endpoints. -/
theorem coneGap_cover {K : Set (Space d)} (hK : IsClosed K)
    (hKs : ∀ q ∈ K, ∀ t : ℝ, 0 ≤ t → t • q ∈ K)
    (hKa : ∀ q ∈ K, ∀ q' ∈ K, q + q' ∈ K)
    {e : Space d} (he : e ∈ interior K) {p : Space d}
    (hp : ∀ q ∈ K, q ≠ 0 → 0 < ⟪p, q⟫_ℝ) {s θ : ℝ} (hs : 0 ≤ s) (hθ : 0 < θ) :
    ∃ F : Finset (Space d), F.Nonempty ∧
      (∀ q' ∈ F, q' ∈ interior K ∧ ⟪p, q'⟫_ℝ ≤ s + θ) ∧
      ∀ q ∈ K, ⟪p, q⟫_ℝ ≤ s → ∃ q' ∈ F, q' - q ∈ K := by
  obtain ⟨γ, hγ, hlow⟩ := coneGap_uniform_lower hK hKs hp
  have hcap := coneGap_cap_isCompact hK hγ hlow s
  obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 he)
  obtain ⟨M, hM, hMpe⟩ : ∃ M : ℝ, 0 < M ∧ M * ⟪p, e⟫_ℝ ≤ θ / 2 := by
    refine ⟨θ / (2 * (|⟪p, e⟫_ℝ| + 1)), by positivity, ?_⟩
    have hM2 : θ / (2 * (|⟪p, e⟫_ℝ| + 1)) * (2 * (|⟪p, e⟫_ℝ| + 1)) = θ := by
      field_simp
    have hpos : 0 < θ / (2 * (|⟪p, e⟫_ℝ| + 1)) := by positivity
    have h1 : θ / (2 * (|⟪p, e⟫_ℝ| + 1)) * ⟪p, e⟫_ℝ ≤
        θ / (2 * (|⟪p, e⟫_ℝ| + 1)) * |⟪p, e⟫_ℝ| :=
      mul_le_mul_of_nonneg_left (le_abs_self _) hpos.le
    nlinarith [abs_nonneg ⟪p, e⟫_ℝ]
  have hδ : 0 < M * ρ / 2 := by positivity
  obtain ⟨t, htcap, htfin, hcover⟩ := finite_cover_balls_of_compact hcap hδ
  have h0K : (0 : Space d) ∈ K := by
    simpa using hKs e (interior_subset he) 0 le_rfl
  have h0cap : (0 : Space d) ∈ {q : Space d | q ∈ K ∧ ⟪p, q⟫_ℝ ≤ s} :=
    ⟨h0K, by simp [hs]⟩
  obtain ⟨c0, hc0t, hc0⟩ : ∃ c ∈ t, (0 : Space d) ∈ Metric.ball c (M * ρ / 2) := by
    simpa using hcover h0cap
  refine ⟨htfin.toFinset.image (fun c => c + M • e), ?_, ?_, ?_⟩
  · exact ⟨c0 + M • e, Finset.mem_image.2 ⟨c0, htfin.mem_toFinset.2 hc0t, rfl⟩⟩
  · intro q' hq'
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hq'
    have hcK := htcap (htfin.mem_toFinset.1 hc)
    refine ⟨coneGap_add_smul_mem_interior hKs hKa hρ hball hM hcK.1, ?_⟩
    rw [inner_add_right, real_inner_smul_right]
    linarith [hcK.2, hMpe]
  · intro q hqK hqs
    obtain ⟨c, hc, hqc⟩ := mem_iUnion₂.1 (hcover (show q ∈ {q : Space d | q ∈ K ∧
      ⟪p, q⟫_ℝ ≤ s} from ⟨hqK, hqs⟩))
    have hcK := htcap hc
    have hdist : ‖c - q‖ < M * ρ := by
      rw [Metric.mem_ball, dist_eq_norm] at hqc
      rw [← norm_neg, neg_sub]
      linarith [hqc]
    refine ⟨c + M • e, Finset.mem_image.2 ⟨c, htfin.mem_toFinset.2 hc, rfl⟩, ?_⟩
    have e' : c + M • e - q = M • e + (c - q) := by abel
    rw [e']
    exact coneGap_smul_add_mem hKs hball hM hdist

/-- Longest cone chains of a set are bounded by its cardinality. -/
theorem coneLongestChain_le_encard_of_subset (K : Set (Space d)) (S : Set (Space d)) :
    coneLongestChain K S ≤ S.encard := by
  show (⨆ (C : Set (Space d)) (_ : C ⊆ S) (_ : IsChain (ConeLE K) C), C.encard) ≤ S.encard
  refine iSup_le fun C => iSup_le fun hC => iSup_le fun _ => Set.encard_le_encard hC

/-- A chain of a finite set `S` of points with `z - y ∈ K` and `⟪p, z - y⟫ ≤ s` lies in one of the
translated intervals `y + [0, q']_K` of a finite family covering the cap; hence the longest chain
length of `S` is at most the largest of the longest chain lengths of these intervals. -/
theorem coneGap_chain_le_sup {K : Set (Space d)} (h0 : (0 : Space d) ∈ K)
    (hKa : ∀ q ∈ K, ∀ q' ∈ K, q + q' ∈ K)
    {p : Space d} (hp : ∀ q ∈ K, q ≠ 0 → 0 < ⟪p, q⟫_ℝ)
    {y : Space d} {s : ℝ} {A S : Set (Space d)} (hSA : S ⊆ A) (hSf : S.Finite)
    (hS : ∀ z ∈ S, z - y ∈ K ∧ ⟪p, z - y⟫_ℝ ≤ s)
    {F : Finset (Space d)} (hF : ∀ q ∈ K, ⟪p, q⟫_ℝ ≤ s → ∃ q' ∈ F, q' - q ∈ K) :
    coneLongestChain K S ≤
      F.sup (fun q' => coneLongestChain K (A ∩ {w | w - y ∈ coneInterval K q'})) := by
  show (⨆ (C : Set (Space d)) (_ : C ⊆ S) (_ : IsChain (ConeLE K) C), C.encard) ≤
    F.sup (fun q' => coneLongestChain K (A ∩ {w | w - y ∈ coneInterval K q'}))
  refine iSup_le fun C => iSup_le fun hCS => iSup_le fun hC => ?_
  rcases C.eq_empty_or_nonempty with rfl | hne
  · simp
  · obtain ⟨c, hcC, hcmax⟩ :=
      Set.exists_max_image C (fun z => ⟪p, z - y⟫_ℝ) (hSf.subset hCS) hne
    have hdown : ∀ c' ∈ C, c - c' ∈ K := by
      intro c' hc'
      by_cases heq : c' = c
      · subst heq
        simpa using h0
      · rcases hC hc' hcC heq with h | h
        · exact h
        · exfalso
          have hpos := hp (c' - c) h (sub_ne_zero.mpr heq)
          have hle := hcmax c' hc'
          have hsplit : ⟪p, c' - y⟫_ℝ = ⟪p, c - y⟫_ℝ + ⟪p, c' - c⟫_ℝ := by
            rw [← inner_add_right]
            congr 1
            abel
          linarith
    obtain ⟨q', hq'F, hq'K⟩ := hF (c - y) (hS c (hCS hcC)).1 (hS c (hCS hcC)).2
    have hsub : C ⊆ A ∩ {w | w - y ∈ coneInterval K q'} := by
      intro c' hc'
      refine ⟨hSA (hCS hc'), ?_⟩
      show c' - y ∈ coneInterval K q'
      refine ⟨(hS c' (hCS hc')).1, ?_⟩
      have e : q' - (c' - y) = (q' - (c - y)) + (c - c') := by abel
      rw [e]
      exact hKa _ hq'K _ (hdown c' hc')
    refine le_trans ?_ (Finset.le_sup (f := fun q' => coneLongestChain K
      (A ∩ {w | w - y ∈ coneInterval K q'})) hq'F)
    exact le_iSup_of_le C (le_iSup_of_le hsub (le_iSup_of_le hC le_rfl))

end ParetoPeeling.HigherDim
