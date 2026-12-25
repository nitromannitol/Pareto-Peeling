import ParetoPeeling.Steps.Thm81.PeelLevels

/-! Finiteness of the ℓ∞ peeling height in positive dimension. -/

open Set Filter
open scoped Topology ENNReal

namespace ParetoPeeling.HigherDim

/-- A coordinate maximum of a finite nonempty cloud is outside the interior
of its ℓ∞ Pareto hull. -/
theorem exists_not_mem_interior_linf_hull {d : ℕ} (i : Fin d)
    {B : Set (Space d)} (hB : B.Finite) (hne : B.Nonempty) :
    ∃ c ∈ B, c ∉ interior (paretoHull linfNorm B) := by
  classical
  obtain ⟨c, hcB, hcmax⟩ := Set.exists_max_image B (fun z : Space d => z i) hB hne
  let e : Space d := WithLp.toLp 2 (fun j => if j = i then 1 else 0)
  have hei : e i = 1 := by simp [e]
  have heother (j : Fin d) (hji : j ≠ i) : e j = 0 := by simp [e, hji]
  have hdom : ∀ t : ℝ, 0 < t → c + t • e ∉ paretoHull linfNorm B := by
    intro t ht hmem
    have hne : c ≠ c + t • e := by
      intro h
      have h0 := congrArg (fun z : Space d => z i) h
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hei, mul_one] at h0
      linarith
    obtain ⟨a, ha, hlt⟩ := hmem c hne
    have hbound : linfNorm (a - c) ≤ linfNorm (a - (c + t • e)) := by
      apply (pi_norm_le_iff_of_nonneg (norm_nonneg (WithLp.ofLp (a - (c + t • e))))).mpr
      intro j
      have hj : |(a - (c + t • e)) j| ≤ linfNorm (a - (c + t • e)) := by
        simpa [linfNorm, Real.norm_eq_abs] using
          (norm_le_pi_norm (WithLp.ofLp (a - (c + t • e))) j)
      change |(a - c) j| ≤ linfNorm (a - (c + t • e))
      by_cases hji : j = i
      · subst j
        change |a i - (c i + t * e i)| ≤ _ at hj
        change |a i - c i| ≤ _
        rw [hei, mul_one] at hj
        have hmax := hcmax a ha
        rw [abs_of_nonpos (by linarith)] at hj
        rw [abs_of_nonpos (by linarith)]
        linarith
      · simpa [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, heother j hji] using hj
    exact (not_lt_of_ge hbound) hlt
  refine ⟨c, hcB, ?_⟩
  intro hc
  have hcont : Continuous fun t : ℝ => c + t • e := by fun_prop
  have hmem : (fun t : ℝ => c + t • e) ⁻¹' interior (paretoHull linfNorm B) ∈ nhds (0 : ℝ) :=
    (isOpen_interior.preimage hcont).mem_nhds (by simpa using hc)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hmem
  have heps : (ε / 2 : ℝ) ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos (by positivity)]
    linarith
  exact hdom (ε / 2) (by positivity) (interior_subset (hball heps))

/-- A nonempty peel interior requires a sampled point in the preceding layer. -/
theorem nonempty_inter_interior_peel_of_mem {d : ℕ} (i : Fin d)
    {A : Set (Space d)} {x : Space d} {j : ℕ}
    (hx : x ∈ interior (peel linfNorm A (j + 1))) :
    (A ∩ interior (peel linfNorm A j)).Nonempty := by
  classical
  let e : Space d := WithLp.toLp 2 (fun j => if j = i then 1 else 0)
  have he : e i = 1 := by simp [e]
  have hne : x + e ≠ x := by
    intro h
    have h0 := congrArg (fun z : Space d => z i) h
    simp only [PiLp.add_apply, he] at h0
    linarith
  obtain ⟨a, ha, _⟩ := (interior_subset hx) (x + e) hne
  exact ⟨a, ha⟩

/-- Each nonempty layer of a finite cloud strictly loses a sampled point. -/
theorem ncard_inter_interior_peel_succ_lt {d : ℕ} (i : Fin d)
    {A : Set (Space d)} (hA : A.Finite) {j : ℕ}
    (hne : (A ∩ interior (peel linfNorm A j)).Nonempty) :
    (A ∩ interior (peel linfNorm A (j + 1))).ncard <
      (A ∩ interior (peel linfNorm A j)).ncard := by
  refine Set.ncard_lt_ncard ?_ (hA.subset Set.inter_subset_left)
  refine Set.ssubset_iff_subset_ne.mpr ⟨Set.inter_subset_inter_right A
    (interior_peel_antitone linfNorm A (Nat.le_succ j)), ?_⟩
  obtain ⟨c, hc, hcint⟩ :=
    exists_not_mem_interior_linf_hull i (hA.subset Set.inter_subset_left) hne
  intro h
  rw [← h] at hc
  exact hcint hc.2

/-- A finite cloud has at most its cardinality many nonempty peel layers. -/
theorem le_ncard_of_mem_interior_peel {d : ℕ} (i : Fin d)
    {A : Set (Space d)} (hA : A.Finite) {x : Space d} {k : ℕ}
    (hx : x ∈ interior (peel linfNorm A k)) : k ≤ A.ncard := by
  have hind : ∀ j ≤ k, (A ∩ interior (peel linfNorm A j)).ncard + j ≤ A.ncard := by
    intro j
    induction j with
    | zero => intro _; simp [peel]
    | succ j ih =>
      intro hj
      have hxj : x ∈ interior (peel linfNorm A (j + 1)) :=
        interior_peel_antitone linfNorm A hj hx
      have hlt := ncard_inter_interior_peel_succ_lt i hA
        (nonempty_inter_interior_peel_of_mem i hxj)
      have := ih (Nat.le_of_succ_le hj)
      omega
  have := hind k le_rfl
  omega

/-- The ℓ∞ height of a finite cloud is bounded by the cloud's cardinality. -/
theorem height_linf_le_ncard {d : ℕ} (i : Fin d)
    {A : Set (Space d)} (hA : A.Finite) (x : Space d) :
    height linfNorm A x ≤ A.ncard := by
  have hsub : {k : ℕ | 1 ≤ k ∧ x ∈ interior (peel linfNorm A k)} ⊆
      Set.Icc 1 A.ncard :=
    fun _ hk => ⟨hk.1, le_ncard_of_mem_interior_peel i hA hk.2⟩
  refine (Set.encard_le_encard hsub).trans_eq ?_
  rw [← Finset.coe_Icc, Set.encard_coe_eq_coe_finsetCard, Nat.card_Icc, Nat.add_sub_cancel]

/-- Finite ℓ∞ clouds have finite height in positive dimension. -/
theorem height_linf_ne_top {d : ℕ} (i : Fin d)
    {A : Set (Space d)} (hA : A.Finite) (x : Space d) : height linfNorm A x ≠ ⊤ :=
  ne_top_of_le_ne_top (ENat.coe_ne_top _) (height_linf_le_ncard i hA x)

end ParetoPeeling.HigherDim
