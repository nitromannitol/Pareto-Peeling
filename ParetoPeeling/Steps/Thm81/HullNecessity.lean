import ParetoPeeling.Proofs.Thm81.ComparisonHull

/-! Necessity of strict signed-cone witnesses for ℓ∞ Pareto hull interiors. -/

open Set Filter
open scoped Topology

namespace ParetoPeeling.HigherDim

/-- Strict improvement after moving in one signed coordinate forces the
original vector into that coordinate's strict cone. -/
theorem mem_strictCone_of_shift_improves {d : ℕ} (i : Fin d) (s : Bool)
    (v : Space d) {t : ℝ} (ht : 0 < t)
    (h : linfNorm (v - t • WithLp.toLp 2 (fun j => if j = i then boolSgn s else 0)) <
      linfNorm v) : v ∈ strictCone i s := by
  classical
  let e : Space d := WithLp.toLp 2 (fun j => if j = i then boolSgn s else 0)
  have hei : e i = boolSgn s := by simp [e]
  have heother (j : Fin d) (hji : j ≠ i) : e j = 0 := by simp [e, hji]
  change linfNorm (v - t • e) < linfNorm v at h
  have hother (j : Fin d) (hji : j ≠ i) : |v j| ≤ linfNorm (v - t • e) := by
    have hj := abs_coord_le_linfNorm (v - t • e) j
    simpa [PiLp.sub_apply, PiLp.smul_apply, heother j hji] using hj
  have hi : linfNorm (v - t • e) < |v i| := by
    by_contra hn
    have hn' : |v i| ≤ linfNorm (v - t • e) := le_of_not_gt hn
    have hv : linfNorm v ≤ linfNorm (v - t • e) :=
      linfNorm_le_of_abs_le (by exact norm_nonneg _) (by
        intro j
        by_cases hji : j = i
        · simpa [hji] using hn'
        · exact hother j hji)
    linarith
  have hvshift : |v i - t * boolSgn s| ≤ linfNorm (v - t • e) := by
    simpa [PiLp.sub_apply, PiLp.smul_apply, hei] using abs_coord_le_linfNorm (v - t • e) i
  have hs : 0 < signedCoord i s v := by
    cases s
    · simp [signedCoord_false, boolSgn] at hvshift ⊢
      by_contra hn
      have hv : 0 ≤ v i := by linarith
      rw [abs_of_nonneg hv] at hi
      rw [abs_of_nonneg (by linarith)] at hvshift
      linarith
    · simp [signedCoord_true, boolSgn] at hvshift ⊢
      by_contra hn
      have hv : v i ≤ 0 := by linarith
      rw [abs_of_nonpos hv] at hi
      rw [abs_of_nonpos (by linarith)] at hvshift
      linarith
  have habs : |v i| = signedCoord i s v := by
    cases s
    · simp only [signedCoord_false] at hs ⊢
      exact abs_of_neg (by linarith)
    · simp only [signedCoord_true] at hs ⊢
      exact abs_of_pos hs
  refine ⟨hs, ?_⟩
  intro j hji
  rw [← habs]
  exact (hother j hji).trans_lt hi

/-- Every point in the interior of the ℓ∞ Pareto hull has a strict witness
in each signed coordinate cone. -/
theorem strict_witness_of_mem_interior_paretoHull {d : ℕ}
    {A : Set (Space d)} {x : Space d}
    (hx : x ∈ interior (paretoHull linfNorm A)) (i : Fin d) (s : Bool) :
    ∃ a ∈ A, a - x ∈ strictCone i s := by
  classical
  let e : Space d := WithLp.toLp 2 (fun j => if j = i then boolSgn s else 0)
  have hei : e i = boolSgn s := by simp [e]
  have hs : boolSgn s ≠ 0 := by cases s <;> simp [boolSgn]
  have hcont : Continuous fun t : ℝ => x + t • e := by fun_prop
  have hmem : (fun t : ℝ => x + t • e) ⁻¹' interior (paretoHull linfNorm A) ∈ nhds (0 : ℝ) :=
    (isOpen_interior.preimage hcont).mem_nhds (by simpa using hx)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hmem
  have ht : 0 < ε / 2 := by positivity
  have heps : (ε / 2 : ℝ) ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos ht]
    linarith
  have hne : x ≠ x + (ε / 2) • e := by
    intro h
    have hi := congrArg (fun z : Space d => z i) h
    simp only [PiLp.add_apply, PiLp.smul_apply, hei, smul_eq_mul] at hi
    have : (ε / 2) * boolSgn s ≠ 0 := mul_ne_zero (ne_of_gt ht) hs
    apply this
    linarith
  obtain ⟨a, ha, hlt⟩ := (interior_subset (hball heps)) x hne
  refine ⟨a, ha, ?_⟩
  apply mem_strictCone_of_shift_improves i s (a - x) ht
  change linfNorm ((a - x) - (ε / 2) • e) < linfNorm (a - x)
  have heq : (a - x) - (ε / 2) • e = a - (x + (ε / 2) • e) := by abel
  rw [heq]
  exact hlt

/-- The geometric characterization of the interior of an ℓ∞ Pareto hull. -/
theorem mem_interior_paretoHull_iff_strict_witnesses {d : ℕ}
    {A : Set (Space d)} {x : Space d} :
    x ∈ interior (paretoHull linfNorm A) ↔
      ∀ ks : Fin d × Bool, ∃ a ∈ A, a - x ∈ strictCone ks.1 ks.2 := by
  constructor
  · intro hx ks
    exact strict_witness_of_mem_interior_paretoHull hx ks.1 ks.2
  · exact mem_interior_paretoHull_of_strict

end ParetoPeeling.HigherDim
