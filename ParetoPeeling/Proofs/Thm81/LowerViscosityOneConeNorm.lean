import ParetoPeeling.Steps.Thm81.DirectionalMonotonicity
import ParetoPeeling.Steps.Thm81.MovingIntervalAux
import ParetoPeeling.Proofs.Thm81.MovingIntervalAuxProofL5

/-! # The one-active-cone geometry (A1): norms, rational points, and cone intervals

Comparison of the Euclidean norm with the coordinate norm `linfNorm`, a bound on the size of a
cone interval, rational approximation in `Space d`, and interiors of cones under positive scaling. -/

open Set Filter Topology Metric
open scoped InnerProductSpace Pointwise

namespace ParetoPeeling.HigherDim

variable {d : ℕ}

/-- The coordinate norm is at most the Euclidean norm. -/
theorem linfNorm_le_norm' (x : Space d) : linfNorm x ≤ ‖x‖ := by
  unfold linfNorm
  exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j => PiLp.norm_apply_le x j

/-- The Euclidean norm is at most `√d` times the coordinate norm. -/
theorem norm_le_sqrt_mul_linfNorm (x : Space d) : ‖x‖ ≤ Real.sqrt d * linfNorm x := by
  have hL : 0 ≤ linfNorm x := norm_nonneg _
  have hi : ∀ j, ‖WithLp.ofLp x j‖ ≤ linfNorm x := fun j => norm_le_pi_norm (WithLp.ofLp x) j
  rw [EuclideanSpace.norm_eq]
  calc Real.sqrt (∑ j, ‖x j‖ ^ 2) ≤ Real.sqrt (∑ _j : Fin d, linfNorm x ^ 2) := by
        apply Real.sqrt_le_sqrt
        exact Finset.sum_le_sum fun j _ => pow_le_pow_left₀ (norm_nonneg _) (hi j) 2
    _ = Real.sqrt d * linfNorm x := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq hL]

/-- Inside a cone interval `[0, Q]_K` the coordinate norm does not exceed that of `Q`. -/
theorem linfCone_interval_linf_le {k : Fin d} {s : Bool} {Q v : Space d}
    (hv : v ∈ coneInterval (linfCone k s) Q) : linfNorm v ≤ linfNorm Q := by
  obtain ⟨hvK, hQv⟩ := hv
  have hv1 : (if s then v k else -v k) = linfNorm v := hvK
  have hQ2 : (if s then (Q - v) k else -(Q - v) k) = linfNorm (Q - v) := hQv
  have hsum : (if s then Q k else -Q k) =
      (if s then v k else -v k) + (if s then (Q - v) k else -(Q - v) k) := by
    cases s
    · simp only [PiLp.sub_apply, Bool.false_eq_true, ↓reduceIte]; ring
    · simp only [PiLp.sub_apply, ↓reduceIte]; ring
  have hnn : 0 ≤ linfNorm (Q - v) := norm_nonneg _
  have hQk : (if s then Q k else -Q k) ≤ linfNorm Q := by
    have h1 : ‖WithLp.ofLp Q k‖ ≤ linfNorm Q := norm_le_pi_norm (WithLp.ofLp Q) k
    rw [Real.norm_eq_abs] at h1
    split_ifs
    · exact le_trans (le_abs_self _) h1
    · exact le_trans (neg_le_abs _) h1
  linarith

/-- A vector of a cone interval `[0, Q]_K` has Euclidean norm at most `√d ‖Q‖`. -/
theorem norm_le_of_mem_coneInterval {k : Fin d} {s : Bool} {Q v : Space d}
    (hv : v ∈ coneInterval (linfCone k s) Q) : ‖v‖ ≤ Real.sqrt d * ‖Q‖ :=
  calc ‖v‖ ≤ Real.sqrt d * linfNorm v := norm_le_sqrt_mul_linfNorm v
    _ ≤ Real.sqrt d * linfNorm Q :=
        mul_le_mul_of_nonneg_left (linfCone_interval_linf_le hv) (Real.sqrt_nonneg _)
    _ ≤ Real.sqrt d * ‖Q‖ :=
        mul_le_mul_of_nonneg_left (linfNorm_le_norm' Q) (Real.sqrt_nonneg _)

/-- Rational points are dense: every point is approximated within any positive radius. -/
theorem exists_ratPoint_near (v : Space d) {ε : ℝ} (hε : 0 < ε) :
    ∃ r : Fin d → ℚ, ‖ratPoint r - v‖ < ε := by
  have hs : 0 < Real.sqrt d + 1 := by positivity
  obtain ⟨r, hr⟩ := thm81RationalDenseLinf_holds d v (ε / (Real.sqrt d + 1)) (by positivity)
  refine ⟨r, lt_of_le_of_lt (norm_le_sqrt_mul_linfNorm (ratPoint r - v)) ?_⟩
  have h1 : Real.sqrt d * linfNorm (ratPoint r - v) ≤ Real.sqrt d * (ε / (Real.sqrt d + 1)) :=
    mul_le_mul_of_nonneg_left hr.le (Real.sqrt_nonneg _)
  have h2 : Real.sqrt d * (ε / (Real.sqrt d + 1)) < ε := by
    rw [← mul_div_assoc, div_lt_iff₀ hs]
    nlinarith [Real.sqrt_nonneg (d : ℝ)]
  linarith

/-- An open set containing a point contains a rational point. -/
theorem exists_ratPoint_mem_of_isOpen {O : Set (Space d)} (hO : IsOpen O) {v : Space d}
    (hv : v ∈ O) : ∃ r : Fin d → ℚ, ratPoint r ∈ O := by
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 hO v hv
  obtain ⟨r, hr⟩ := exists_ratPoint_near v hρ
  exact ⟨r, hball (by rw [Metric.mem_ball, dist_eq_norm]; exact hr)⟩

/-- Rational combinations of rational points are rational points. -/
theorem ratPoint_comb (a b : ℚ) (r r' : Fin d → ℚ) :
    ratPoint (fun j => a * r j + b * r' j) = (a : ℝ) • ratPoint r + (b : ℝ) • ratPoint r' := by
  unfold ratPoint
  ext j
  simp

/-- Interior points of a cone stay interior under positive scaling. -/
theorem linfCone_interior_smul {k : Fin d} {s : Bool} {q : Space d}
    (hq : q ∈ interior (linfCone k s)) {t : ℝ} (ht : 0 < t) :
    t • q ∈ interior (linfCone k s) := by
  have hsub : t • linfCone k s ⊆ linfCone k s := by
    rintro _ ⟨x, hx, rfl⟩
    exact linfCone_smul_mem k s hx ht.le
  have h1 : t • q ∈ t • interior (linfCone k s) := Set.smul_mem_smul_set hq
  rw [← interior_smul₀ ht.ne'] at h1
  exact interior_mono hsub h1

end ParetoPeeling.HigherDim
