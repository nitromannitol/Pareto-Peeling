import ParetoPeeling.Steps.Sec8.Thm81

/-! Nested higher-dimensional peels and the height of a point. -/

open Set
open scoped Topology

namespace ParetoPeeling.Thm81

/-- Higher-dimensional Pareto hulls are monotone in the point set. -/
theorem higherDim_paretoHull_mono {d : ℕ} (φ : HigherDim.Space d → ℝ)
    {A B : Set (HigherDim.Space d)} (hAB : A ⊆ B) :
    HigherDim.paretoHull φ A ⊆ HigherDim.paretoHull φ B := by
  intro x hx y hy
  obtain ⟨a, ha, hlt⟩ := hx y hy
  exact ⟨a, hAB ha, hlt⟩

/-- Successive higher-dimensional peels are nested. -/
theorem higherDim_peel_succ_subset {d : ℕ} (φ : HigherDim.Space d → ℝ)
    (A : Set (HigherDim.Space d)) (k : ℕ) :
    HigherDim.peel φ A (k + 1) ⊆ HigherDim.peel φ A k := by
  induction k with
  | zero => exact Set.subset_univ _
  | succ k ih =>
    exact higherDim_paretoHull_mono φ (Set.inter_subset_inter_right A (interior_mono ih))

/-- Higher-dimensional peel interiors are nested. -/
theorem higherDim_interior_peel_antitone {d : ℕ} (φ : HigherDim.Space d → ℝ)
    (A : Set (HigherDim.Space d)) :
    Antitone fun k => interior (HigherDim.peel φ A k) :=
  fun _ _ h => interior_mono ((antitone_nat_of_succ_le (higherDim_peel_succ_subset φ A)) h)

/-- Membership in the kth peel interior gives extended height at least k. -/
theorem higherDim_le_height_of_mem_interior_peel {d : ℕ} (φ : HigherDim.Space d → ℝ)
    (A : Set (HigherDim.Space d)) {x : HigherDim.Space d} {k : ℕ}
    (hx : x ∈ interior (HigherDim.peel φ A k)) :
    (k : ℕ∞) ≤ HigherDim.height φ A x := by
  have hIcc : (Set.Icc 1 k).encard = k := by
    rw [← Finset.coe_Icc, Set.encard_coe_eq_coe_finsetCard, Nat.card_Icc, Nat.add_sub_cancel]
  rw [← hIcc]
  apply Set.encard_le_encard
  intro i hi
  exact ⟨hi.1, higherDim_interior_peel_antitone φ A hi.2 hx⟩

/-- For finite extended height, peel membership gives the same real height bound. -/
theorem higherDim_le_heightReal_of_mem_interior_peel {d : ℕ} (φ : HigherDim.Space d → ℝ)
    (A : Set (HigherDim.Space d)) {x : HigherDim.Space d} {k : ℕ}
    (hx : x ∈ interior (HigherDim.peel φ A k))
    (hfinite : HigherDim.height φ A x ≠ ⊤) :
    (k : ℝ) ≤ HigherDim.heightReal φ A x := by
  have h := higherDim_le_height_of_mem_interior_peel φ A hx
  have hnat : k ≤ (HigherDim.height φ A x).toNat := by
    apply ENat.coe_le_coe.mp
    rw [ENat.coe_toNat hfinite]
    exact h
  change (k : ℝ) ≤ ((HigherDim.height φ A x).toNat : ℝ)
  exact_mod_cast hnat

/-- Every finite nonempty set has a point outside the interior of its ℓ∞ Pareto hull. -/
theorem exists_not_mem_interior_linf_paretoHull {B : Set Space3}
    (hB : B.Finite) (hne : B.Nonempty) :
    ∃ c ∈ B, c ∉ interior (HigherDim.paretoHull HigherDim.linfNorm B) := by
  obtain ⟨c, hcB, hcmax⟩ := Set.exists_max_image B (fun z : Space3 => z 0) hB hne
  let e : Space3 := WithLp.toLp 2 ![1, 0, 0]
  have he0 : e 0 = 1 := by simp [e]
  have he1 : e 1 = 0 := by simp [e]
  have he2 : e 2 = 0 := by simp [e]
  have hdom : ∀ t : ℝ, 0 < t → c + t • e ∉
      HigherDim.paretoHull HigherDim.linfNorm B := by
    intro t ht hmem
    have hne : c ≠ c + t • e := by
      intro h
      have h0 := congrArg (fun z : Space3 => z 0) h
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, he0, mul_one] at h0
      linarith
    obtain ⟨a, ha, hlt⟩ := hmem c hne
    have hbound : HigherDim.linfNorm (a - c) ≤ HigherDim.linfNorm (a - (c + t • e)) := by
      apply (pi_norm_le_iff_of_nonneg (norm_nonneg (WithLp.ofLp (a - (c + t • e))))).mpr
      intro i
      have hi : |(a - (c + t • e)) i| ≤ HigherDim.linfNorm (a - (c + t • e)) := by
        simpa [HigherDim.linfNorm, Real.norm_eq_abs] using
          (norm_le_pi_norm (WithLp.ofLp (a - (c + t • e))) i)
      change |(a - c) i| ≤ HigherDim.linfNorm (a - (c + t • e))
      fin_cases i
      · change |a 0 - (c 0 + t * e 0)| ≤ _ at hi
        change |a 0 - c 0| ≤ _
        rw [he0, mul_one] at hi
        have hmax := hcmax a ha
        rw [abs_of_nonpos (by linarith)] at hi
        rw [abs_of_nonpos (by linarith)]
        linarith
      · simpa [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, he1] using hi
      · simpa [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, he2] using hi
    exact (not_lt_of_ge hbound) hlt
  refine ⟨c, hcB, ?_⟩
  intro hc
  have hcont : Continuous fun t : ℝ => c + t • e := by fun_prop
  have hmem : (fun t : ℝ => c + t • e) ⁻¹'
      interior (HigherDim.paretoHull HigherDim.linfNorm B) ∈ nhds (0 : ℝ) :=
    (isOpen_interior.preimage hcont).mem_nhds (by simpa using hc)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hmem
  have heps : (ε / 2 : ℝ) ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos (by positivity)]
    linarith
  exact hdom (ε / 2) (by positivity) (interior_subset (hball heps))

/-- A nonempty peel interior has a sample point in the preceding layer. -/
theorem nonempty_inter_interior_linf_peel_of_mem {A : Set Space3} {x : Space3} {j : ℕ}
    (hx : x ∈ interior (HigherDim.peel HigherDim.linfNorm A (j + 1))) :
    (A ∩ interior (HigherDim.peel HigherDim.linfNorm A j)).Nonempty := by
  obtain ⟨y, hy⟩ := exists_ne x
  obtain ⟨a, ha, _⟩ := (interior_subset hx) y hy
  exact ⟨a, ha⟩

/-- Every nonempty layer of a finite set strictly loses points at the next peel. -/
theorem ncard_inter_interior_linf_peel_succ_lt {A : Set Space3} (hA : A.Finite) {j : ℕ}
    (hne : (A ∩ interior (HigherDim.peel HigherDim.linfNorm A j)).Nonempty) :
    (A ∩ interior (HigherDim.peel HigherDim.linfNorm A (j + 1))).ncard <
      (A ∩ interior (HigherDim.peel HigherDim.linfNorm A j)).ncard := by
  refine Set.ncard_lt_ncard ?_ (hA.subset Set.inter_subset_left)
  refine Set.ssubset_iff_subset_ne.mpr ⟨Set.inter_subset_inter_right A
    (higherDim_interior_peel_antitone HigherDim.linfNorm A (Nat.le_succ j)), ?_⟩
  obtain ⟨c, hc, hcint⟩ :=
    exists_not_mem_interior_linf_paretoHull (hA.subset Set.inter_subset_left) hne
  intro h
  rw [← h] at hc
  exact hcint hc.2

/-- For a finite sample, a point in the kth peel interior has k at most the sample size. -/
theorem le_ncard_of_mem_interior_linf_peel {A : Set Space3} (hA : A.Finite)
    {x : Space3} {k : ℕ} (hx : x ∈ interior (HigherDim.peel HigherDim.linfNorm A k)) :
    k ≤ A.ncard := by
  have hind : ∀ j ≤ k, (A ∩ interior (HigherDim.peel HigherDim.linfNorm A j)).ncard + j ≤
      A.ncard := by
    intro j
    induction j with
    | zero => intro _; simp [HigherDim.peel]
    | succ j ih =>
      intro hj
      have hxj : x ∈ interior (HigherDim.peel HigherDim.linfNorm A (j + 1)) :=
        higherDim_interior_peel_antitone HigherDim.linfNorm A hj hx
      have hlt := ncard_inter_interior_linf_peel_succ_lt hA
        (nonempty_inter_interior_linf_peel_of_mem hxj)
      have := ih (Nat.le_of_succ_le hj)
      omega
  have := hind k le_rfl
  omega

/-- The extended ℓ∞ height of a finite sample is bounded by the sample size. -/
theorem linf_height_le_ncard {A : Set Space3} (hA : A.Finite) (x : Space3) :
    HigherDim.height HigherDim.linfNorm A x ≤ A.ncard := by
  have hsub : {k : ℕ | 1 ≤ k ∧ x ∈ interior (HigherDim.peel HigherDim.linfNorm A k)} ⊆
      Set.Icc 1 A.ncard :=
    fun _ hk => ⟨hk.1, le_ncard_of_mem_interior_linf_peel hA hk.2⟩
  refine (Set.encard_le_encard hsub).trans_eq ?_
  rw [← Finset.coe_Icc, Set.encard_coe_eq_coe_finsetCard, Nat.card_Icc, Nat.add_sub_cancel]

/-- Finite ℓ∞ samples have finite extended height. -/
theorem linf_height_ne_top {A : Set Space3} (hA : A.Finite) (x : Space3) :
    HigherDim.height HigherDim.linfNorm A x ≠ ⊤ :=
  ne_top_of_le_ne_top (ENat.coe_ne_top _) (linf_height_le_ncard hA x)

/-- For a finite sample, the kth peel interior implies real height at least k. -/
theorem le_linf_heightReal_of_mem_interior_peel {A : Set Space3} (hA : A.Finite)
    {x : Space3} {k : ℕ} (hx : x ∈ interior (HigherDim.peel HigherDim.linfNorm A k)) :
    (k : ℝ) ≤ HigherDim.heightReal HigherDim.linfNorm A x :=
  higherDim_le_heightReal_of_mem_interior_peel HigherDim.linfNorm A hx (linf_height_ne_top hA x)

end ParetoPeeling.Thm81
