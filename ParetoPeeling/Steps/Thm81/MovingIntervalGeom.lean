import ParetoPeeling.Steps.Thm81.ChainShapeEnclosure
import ParetoPeeling.Steps.Thm81.ConeInterior
import ParetoPeeling.Steps.Thm81.DirectionalMonotonicity
import ParetoPeeling.Steps.Thm81.Chains

/-! # Geometry of cone intervals for the moving-interval enclosure

Sup-norm and Euclidean comparisons, sup-norm neighbourhoods of compact sets, the coordinate
`sigmaK` of a signed cone with its margin at interior points, the interior of nearby rational
data, and the two enclosures of translated cone intervals used in the assembly of
`Thm81MovingIntervalBounds`. Everything is elementary. -/

open Set Filter Topology

namespace ParetoPeeling.HigherDim

/-- A coordinate of a vector is bounded by its Euclidean norm. -/
theorem abs_apply_le_norm_euclid {d : ℕ} (v : Space d) (j : Fin d) : |v j| ≤ ‖v‖ := by
  rw [EuclideanSpace.norm_eq]
  calc |v j| = ‖v j‖ := (Real.norm_eq_abs _).symm
    _ = Real.sqrt (‖v j‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ Real.sqrt (∑ i, ‖v i‖ ^ 2) :=
        Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun i => ‖WithLp.ofLp v i‖ ^ 2)
          (fun i _ => sq_nonneg _) (Finset.mem_univ j))

/-- The sup-norm is at most the Euclidean norm. -/
theorem linfNorm_le_norm_euclid {d : ℕ} (v : Space d) : linfNorm v ≤ ‖v‖ :=
  linfNorm_le_of_forall_abs_le (norm_nonneg v) fun j => abs_apply_le_norm_euclid v j

/-- The Euclidean norm is at most `d` times the sup-norm. -/
theorem norm_le_card_mul_linfNorm {d : ℕ} (v : Space d) :
    ‖v‖ ≤ (d : ℝ) * linfNorm v := by
  have hL : 0 ≤ linfNorm v := by unfold linfNorm; exact norm_nonneg _
  rw [EuclideanSpace.norm_eq]
  have hsq : ∀ i, ‖v i‖ ^ 2 ≤ linfNorm v ^ 2 := fun i => by
    have h := abs_coordinate_le_linfNorm v i
    rw [Real.norm_eq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h 2
  have hsum : ∑ i, ‖v i‖ ^ 2 ≤ (d : ℝ) * linfNorm v ^ 2 := by
    calc ∑ i, ‖v i‖ ^ 2 ≤ ∑ _i : Fin d, linfNorm v ^ 2 := Finset.sum_le_sum fun i _ => hsq i
      _ = (d : ℝ) * linfNorm v ^ 2 := by simp
  have hd : (d : ℝ) * linfNorm v ^ 2 ≤ ((d : ℝ) * linfNorm v) ^ 2 := by
    rcases Nat.eq_zero_or_pos d with h | h
    · simp [h]
    · have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast h
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ d) (sq_nonneg (linfNorm v))]
  have hpos : 0 ≤ (d : ℝ) * linfNorm v := mul_nonneg (Nat.cast_nonneg d) hL
  calc Real.sqrt (∑ i, ‖v i‖ ^ 2) ≤ Real.sqrt (((d : ℝ) * linfNorm v) ^ 2) :=
        Real.sqrt_le_sqrt (hsum.trans hd)
    _ = (d : ℝ) * linfNorm v := Real.sqrt_sq hpos

/-- A sup-norm neighbourhood of a compact set inside an open set. -/
theorem exists_linf_nbhd_of_compact {d : ℕ} {C U : Set (Space d)} (hC : IsCompact C)
    (hU : IsOpen U) (hCU : C ⊆ U) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ c ∈ C, ∀ z : Space d, linfNorm (z - c) < δ → z ∈ U := by
  obtain ⟨δ₀, hδ₀, hsub⟩ := hC.exists_thickening_subset_open hU hCU
  refine ⟨δ₀ / ((d : ℝ) + 1), by positivity, fun c hc z hz => hsub ?_⟩
  rw [Metric.mem_thickening_iff]
  refine ⟨c, hc, ?_⟩
  rw [dist_eq_norm]
  have h1 : (d : ℝ) * linfNorm (z - c) ≤ (d : ℝ) * (δ₀ / ((d : ℝ) + 1)) :=
    mul_le_mul_of_nonneg_left hz.le (Nat.cast_nonneg d)
  have h2 : (d : ℝ) * (δ₀ / ((d : ℝ) + 1)) < δ₀ := by
    rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
    nlinarith
  exact lt_of_le_of_lt (norm_le_card_mul_linfNorm _) (lt_of_le_of_lt h1 h2)

/-- The vector with value `c` at the coordinate `j` and zero elsewhere. -/
noncomputable def axisVec {d : ℕ} (j : Fin d) (c : ℝ) : Space d :=
  WithLp.toLp 2 (fun i => if i = j then c else 0)

theorem axisVec_apply {d : ℕ} (j : Fin d) (c : ℝ) (i : Fin d) :
    axisVec j c i = if i = j then c else 0 := by
  simp [axisVec]

theorem linfNorm_axisVec_le {d : ℕ} (j : Fin d) (c : ℝ) :
    linfNorm (axisVec j c) ≤ |c| := by
  apply linfNorm_le_of_forall_abs_le (abs_nonneg c)
  intro i
  rw [axisVec_apply]
  split_ifs
  · simp
  · simp

/-- The sign coordinate of the signed cone `(k, s)`. -/
noncomputable def sigmaK {d : ℕ} (k : Fin d) (s : Bool) (z : Space d) : ℝ :=
  if s then z k else -z k

theorem linfNorm_smul_unitDir_le {d : ℕ} (k : Fin d) (s : Bool) (c : ℝ) :
    linfNorm (c • unitDir k s) ≤ |c| := by
  apply linfNorm_le_of_forall_abs_le (abs_nonneg c)
  intro i
  by_cases hi : i = k
  · subst hi
    cases s
    · simp [unitDir]
    · simp [unitDir]
  · simp [unitDir, hi]

/-- Moving along the axis changes the sign coordinate by the same amount. -/
theorem sigmaK_add_smul_unitDir {d : ℕ} (k : Fin d) (s : Bool) (q : Space d) (c : ℝ) :
    sigmaK k s (q + c • unitDir k s) = sigmaK k s q + c := by
  cases s
  · simp [sigmaK, unitDir]; ring
  · simp [sigmaK, unitDir]

/-- Moving along the axis does not change the other coordinates. -/
theorem apply_add_smul_unitDir_of_ne {d : ℕ} (k : Fin d) (s : Bool) (q : Space d) (c : ℝ)
    {j : Fin d} (hj : j ≠ k) : (q + c • unitDir k s) j = q j := by
  simp [unitDir, hj]

/-- The sign coordinate is bounded by the sup-norm of a difference. -/
theorem abs_sigmaK_sub_le {d : ℕ} (k : Fin d) (s : Bool) (z w : Space d) :
    |sigmaK k s z - sigmaK k s w| ≤ linfNorm (z - w) := by
  have h := abs_coordinate_le_linfNorm (z - w) k
  have h' : z k - w k = (z - w) k := by simp
  unfold sigmaK
  cases s
  · simp only [Bool.false_eq_true, if_false]
    rw [show -z k - -w k = -(z k - w k) by ring, abs_neg, h']
    exact h
  · simp only [if_true]
    rw [h']
    exact h

/-- A margin at an interior point of a signed cone: the sign coordinate exceeds every other
coordinate by a fixed positive amount. -/
theorem exists_margin_of_mem_interior {d : ℕ} {k : Fin d} {s : Bool} {q : Space d}
    (hq : q ∈ interior (linfCone k s)) :
    ∃ μ : ℝ, 0 < μ ∧ μ ≤ sigmaK k s q ∧ ∀ j : Fin d, j ≠ k → |q j| + μ ≤ sigmaK k s q := by
  obtain ⟨δ, hδ, hball⟩ := exists_linf_nbhd_of_compact isCompact_singleton isOpen_interior
    (singleton_subset_iff.2 hq)
  have hK : ∀ z : Space d, linfNorm (z - q) < δ → z ∈ linfCone k s := fun z hz =>
    interior_subset (hball q rfl z hz)
  refine ⟨δ / 2, by positivity, ?_, ?_⟩
  · -- the sign coordinate is at least `δ / 2`
    have hz := hK (q + (-(δ / 2)) • unitDir k s) (by
      have e : q + (-(δ / 2)) • unitDir k s - q = (-(δ / 2)) • unitDir k s := by abel
      rw [e]
      refine lt_of_le_of_lt (linfNorm_smul_unitDir_le k s _) ?_
      rw [abs_neg, abs_of_pos (by positivity)]
      linarith)
    have hmem : sigmaK k s (q + (-(δ / 2)) • unitDir k s) =
        linfNorm (q + (-(δ / 2)) • unitDir k s) := hz
    rw [sigmaK_add_smul_unitDir] at hmem
    have hnn : 0 ≤ linfNorm (q + (-(δ / 2)) • unitDir k s) := by
      unfold linfNorm; exact norm_nonneg _
    linarith
  · intro j hj
    set t : ℝ := if 0 ≤ q j then δ / 2 else -(δ / 2) with ht
    have ht_abs : |q j + t| = |q j| + δ / 2 := by
      by_cases h : 0 ≤ q j
      · rw [ht, if_pos h, abs_of_nonneg h, abs_of_nonneg (by linarith)]
      · rw [ht, if_neg h, abs_of_neg (by linarith [not_le.1 h])]
        rw [abs_of_neg (by linarith [not_le.1 h])]
        ring
    have ht_small : |t| < δ := by
      rw [ht]
      split_ifs
      · rw [abs_of_pos (by linarith)]; linarith
      · rw [abs_neg, abs_of_pos (by linarith)]; linarith
    have hz := hK (q + axisVec j t) (by
      have e : q + axisVec j t - q = axisVec j t := by abel
      rw [e]
      exact lt_of_le_of_lt (linfNorm_axisVec_le j t) ht_small)
    have hmem : sigmaK k s (q + axisVec j t) = linfNorm (q + axisVec j t) := hz
    have hk : (q + axisVec j t) k = q k := by
      rw [PiLp.add_apply, axisVec_apply, if_neg (Ne.symm hj), add_zero]
    have hsig : sigmaK k s (q + axisVec j t) = sigmaK k s q := by
      unfold sigmaK
      rw [hk]
    have hcoord : |(q + axisVec j t) j| ≤ linfNorm (q + axisVec j t) :=
      abs_coordinate_le_linfNorm _ j
    have hj' : (q + axisVec j t) j = q j + t := by
      rw [PiLp.add_apply, axisVec_apply, if_pos rfl]
    rw [hj'] at hcoord
    rw [hsig] at hmem
    linarith [ht_abs]

/-- Rational data near `q + c e` lie in the interior of the cone, given a margin `μ` of `q`. -/
theorem mem_interior_of_near_axis {d : ℕ} {k : Fin d} {s : Bool} {q r : Space d} {μ : ℝ}
    (hμσ : μ ≤ sigmaK k s q) (hμj : ∀ j : Fin d, j ≠ k → |q j| + μ ≤ sigmaK k s q)
    {κ c : ℝ} (hκ : 0 < κ) (hA : κ / 4 - c ≤ μ) (_hB : κ / 8 < sigmaK k s q + c)
    (hr : linfNorm (r - (q + c • unitDir k s)) < κ / 8) :
    r ∈ interior (linfCone k s) := by
  have hdiff : |sigmaK k s r - sigmaK k s (q + c • unitDir k s)| < κ / 8 :=
    lt_of_le_of_lt (abs_sigmaK_sub_le k s r _) hr
  rw [sigmaK_add_smul_unitDir] at hdiff
  have hsr : sigmaK k s q + c - κ / 8 < sigmaK k s r := by linarith [(abs_lt.1 hdiff).1]
  apply mem_interior_linfCone_of_strict k s r
  · show 0 < sigmaK k s r
    exact lt_trans (by linarith [_hB]) hsr
  · intro j hj
    show |r j| < sigmaK k s r
    have hcoord : |r j - (q + c • unitDir k s) j| < κ / 8 := by
      have h := abs_coordinate_le_linfNorm (r - (q + c • unitDir k s)) j
      rw [PiLp.sub_apply] at h
      exact lt_of_le_of_lt h hr
    rw [apply_add_smul_unitDir_of_ne k s q c hj] at hcoord
    have h1 : |r j| < |q j| + κ / 8 := by
      have := abs_sub_abs_le_abs_sub (r j) (q j)
      linarith
    have h3 := hμj j hj
    linarith

/-- Outer rational data lie in the interior of the cone. -/
theorem mem_interior_of_near_outer {d : ℕ} {k : Fin d} {s : Bool} {q r : Space d} {μ : ℝ}
    (hμ : 0 < μ) (hμσ : μ ≤ sigmaK k s q)
    (hμj : ∀ j : Fin d, j ≠ k → |q j| + μ ≤ sigmaK k s q) {κ : ℝ} (hκ : 0 < κ)
    (hr : linfNorm (r - (q + (3 * κ) • unitDir k s)) < κ / 8) :
    r ∈ interior (linfCone k s) :=
  mem_interior_of_near_axis hμσ hμj hκ (by linarith) (by linarith) hr

/-- Inner rational data lie in the interior of the cone, for `κ ≤ μ / 4`. -/
theorem mem_interior_of_near_inner {d : ℕ} {k : Fin d} {s : Bool} {q r : Space d} {μ : ℝ}
    (hμσ : μ ≤ sigmaK k s q)
    (hμj : ∀ j : Fin d, j ≠ k → |q j| + μ ≤ sigmaK k s q) {κ : ℝ} (hκ : 0 < κ)
    (hκμ : κ ≤ μ / 4)
    (hr : linfNorm (r - (q + (-(3 * κ)) • unitDir k s)) < κ / 8) :
    r ∈ interior (linfCone k s) :=
  mem_interior_of_near_axis hμσ hμj hκ (by linarith) (by linarith [hμσ, hκμ]) hr

/-- The sup-norm of a negation. -/
theorem linfNorm_neg' {d : ℕ} (v : Space d) : linfNorm (-v) = linfNorm v := by
  simp [linfNorm]

/-- **Outer enclosure.** If `a` is close to `x - κ e` and `r` close to `q + 3κ e`, and `y` is
close to `x`, then the translate `y + [0,q]_K` lies in the translate `a + [0,r]_K`. -/
theorem coneInterval_translate_subset_outer {d : ℕ} {k : Fin d} {s : Bool} {κ : ℝ}
    (hκ : 0 < κ) {x y a q r : Space d}
    (ha : linfNorm (a - (x - κ • unitDir k s)) < κ / 8)
    (hr : linfNorm (r - (q + (3 * κ) • unitDir k s)) < κ / 8)
    (hy : linfNorm (y - x) < κ / 8) :
    (fun w : Space d => w - y) ⁻¹' coneInterval (linfCone k s) q ⊆
      (fun w : Space d => w - a) ⁻¹' coneInterval (linfCone k s) r := by
  intro w hw
  have hw' : w - y ∈ coneInterval (linfCone k s) q := hw
  obtain ⟨hu, hqu⟩ := hw'
  have hya : y - a ∈ linfCone k s := by
    apply mem_linfCone_of_linfNorm_sub_lt k s hκ
    have e1 : y - a - κ • unitDir k s = (y - x) - (a - (x - κ • unitDir k s)) := by abel
    rw [e1]
    refine lt_of_le_of_lt (linfNorm_sub_le' _ _) ?_
    linarith
  have hwa : w - a ∈ linfCone k s := by
    have e2 : w - a = (w - y) + (y - a) := by abel
    rw [e2]
    exact linfCone_add_mem k s hu hya
  have hv : (r - q) + (a - y) ∈ linfCone k s := by
    apply mem_linfCone_of_linfNorm_sub_lt k s (κ := 2 * κ) (by positivity)
    have e3 : (r - q) + (a - y) - (2 * κ) • unitDir k s
        = ((r - (q + (3 * κ) • unitDir k s)) + (a - (x - κ • unitDir k s))) - (y - x) := by
      module
    rw [e3]
    have h1 := linfNorm_sub_le' ((r - (q + (3 * κ) • unitDir k s)) +
      (a - (x - κ • unitDir k s))) (y - x)
    have h2 := linfNorm_add_le' (r - (q + (3 * κ) • unitDir k s))
      (a - (x - κ • unitDir k s))
    linarith
  refine ⟨hwa, ?_⟩
  have e4 : r - (w - a) = (q - (w - y)) + ((r - q) + (a - y)) := by abel
  rw [e4]
  exact linfCone_add_mem k s hqu hv

/-- **Inner enclosure.** If `a'` is close to `x + κ e` and `r'` close to `q - 3κ e`, and `y` is
close to `x`, then the translate `a' + [0,r']_K` lies in the translate `y + [0,q]_K`. -/
theorem coneInterval_translate_subset_inner {d : ℕ} {k : Fin d} {s : Bool} {κ : ℝ}
    (hκ : 0 < κ) {x y a' q r' : Space d}
    (ha : linfNorm (a' - (x + κ • unitDir k s)) < κ / 8)
    (hr : linfNorm (r' - (q + (-(3 * κ)) • unitDir k s)) < κ / 8)
    (hy : linfNorm (y - x) < κ / 8) :
    (fun w : Space d => w - a') ⁻¹' coneInterval (linfCone k s) r' ⊆
      (fun w : Space d => w - y) ⁻¹' coneInterval (linfCone k s) q := by
  intro w hw
  have hw' : w - a' ∈ coneInterval (linfCone k s) r' := hw
  obtain ⟨hz, hrz⟩ := hw'
  have hay : a' - y ∈ linfCone k s := by
    apply mem_linfCone_of_linfNorm_sub_lt k s hκ
    have e1 : a' - y - κ • unitDir k s = (a' - (x + κ • unitDir k s)) - (y - x) := by abel
    rw [e1]
    refine lt_of_le_of_lt (linfNorm_sub_le' _ _) ?_
    linarith
  have hwy : w - y ∈ linfCone k s := by
    have e2 : w - y = (w - a') + (a' - y) := by abel
    rw [e2]
    exact linfCone_add_mem k s hz hay
  have hv : (q - r') + (y - a') ∈ linfCone k s := by
    apply mem_linfCone_of_linfNorm_sub_lt k s (κ := 2 * κ) (by positivity)
    have e3 : (q - r') + (y - a') - (2 * κ) • unitDir k s
        = -((r' - (q + (-(3 * κ)) • unitDir k s)) + (a' - (x + κ • unitDir k s))) + (y - x) := by
      module
    rw [e3]
    have h1 := linfNorm_add_le' (-((r' - (q + (-(3 * κ)) • unitDir k s)) +
      (a' - (x + κ • unitDir k s)))) (y - x)
    have h2 := linfNorm_neg' ((r' - (q + (-(3 * κ)) • unitDir k s)) +
      (a' - (x + κ • unitDir k s)))
    have h3 := linfNorm_add_le' (r' - (q + (-(3 * κ)) • unitDir k s))
      (a' - (x + κ • unitDir k s))
    linarith
  refine ⟨hwy, ?_⟩
  have e4 : q - (w - y) = (r' - (w - a')) + ((q - r') + (y - a')) := by abel
  rw [e4]
  exact linfCone_add_mem k s hrz hv

end ParetoPeeling.HigherDim
