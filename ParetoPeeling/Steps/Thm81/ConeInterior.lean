import ParetoPeeling.Steps.Thm81.StrictChains

/-! Interior geometry of the signed supremum-norm cones. -/

open Set

namespace ParetoPeeling.HigherDim

/-- Strict coordinate dominance places a vector in the cone interior. -/
theorem mem_interior_linfCone_of_strict {d : ℕ} (k : Fin d) (s : Bool)
    (x : Space d) (hpos : 0 < (if s then x k else -x k))
    (hstrict : ∀ j, j ≠ k → |x j| < (if s then x k else -x k)) :
    x ∈ interior (linfCone k s) := by
  let σ : Space d → ℝ := fun z => if s then z k else -z k
  let U : Set (Space d) := {z | 0 < σ z ∧ ∀ j, j ≠ k → |z j| < σ z}
  have hc (j : Fin d) : Continuous (fun z : Space d => z j) :=
    PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) j
  have hs : Continuous σ := by
    dsimp [σ]
    cases s <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · exact (hc k).neg
    · exact hc k
  have hUopen : IsOpen U := by
    have hcoord : IsOpen {z : Space d | ∀ j, j ≠ k → |z j| < σ z} := by
      have heq : {z : Space d | ∀ j, j ≠ k → |z j| < σ z} =
          ⋂ j, {z | j ≠ k → |z j| < σ z} := by ext z; simp
      rw [heq]
      apply isOpen_iInter_of_finite
      intro j
      by_cases hj : j = k
      · simp [hj]
      · convert isOpen_lt (hc j).abs hs using 1
        ext z
        simp [hj]
    exact (isOpen_lt continuous_const hs).inter hcoord
  have hUsub : U ⊆ linfCone k s := by
    intro z hz
    have hnonneg : 0 ≤ σ z := hz.1.le
    have hcoord : |z k| = σ z := by
      dsimp [σ] at hnonneg ⊢
      cases s <;> simp only [Bool.false_eq_true, ↓reduceIte] at *
      · exact abs_of_nonpos (neg_nonneg.mp hnonneg)
      · exact abs_of_nonneg hnonneg
    have hle : linfNorm z ≤ σ z := by
      change ‖WithLp.ofLp z‖ ≤ σ z
      apply (pi_norm_le_iff_of_nonneg hnonneg).2
      intro j
      by_cases hj : j = k
      · subst j
        simpa [Real.norm_eq_abs] using hcoord.le
      · simpa [Real.norm_eq_abs] using (hz.2 j hj).le
    have hge : σ z ≤ linfNorm z := by
      rw [← hcoord]
      exact abs_coordinate_le_linfNorm z k
    change σ z = linfNorm z
    exact le_antisymm hge hle
  exact (interior_maximal hUsub hUopen) ⟨hpos, hstrict⟩

/-- Every nonzero cone vector outside the interior lies on a coordinate
facet: some other coordinate equals the signed or opposite signed axis. -/
theorem linfCone_facet_of_not_mem_interior {d : ℕ} (k : Fin d) (s : Bool)
    (x : Space d) (hx : x ∈ linfCone k s) (hx0 : x ≠ 0)
    (hnot : x ∉ interior (linfCone k s)) :
    ∃ j : Fin d, j ≠ k ∧ (x j = x k ∨ x j = -x k) := by
  have hσ : (if s then x k else -x k) = linfNorm x := hx
  have hnorm : 0 < linfNorm x := by
    change 0 < ‖WithLp.ofLp x‖
    apply norm_pos_iff.mpr
    intro h
    apply hx0
    simpa using h
  have hpos : 0 < (if s then x k else -x k) := by rw [hσ]; exact hnorm
  have heq : ∃ j : Fin d, j ≠ k ∧ |x j| = (if s then x k else -x k) := by
    by_contra h
    apply hnot
    apply mem_interior_linfCone_of_strict k s x hpos
    intro j hj
    have hle : |x j| ≤ (if s then x k else -x k) := by
      rw [hσ]
      exact abs_coordinate_le_linfNorm x j
    exact lt_of_le_of_ne hle (fun he => h ⟨j, hj, he⟩)
  obtain ⟨j, hj, he⟩ := heq
  refine ⟨j, hj, ?_⟩
  cases s <;> simp only [Bool.false_eq_true, ↓reduceIte] at he
  · rcases le_total 0 (x j) with hp | hn
    · rw [abs_of_nonneg hp] at he
      right; linarith
    · rw [abs_of_nonpos hn] at he
      left; linarith
  · rcases le_total 0 (x j) with hp | hn
    · rw [abs_of_nonneg hp] at he
      left; linarith
    · rw [abs_of_nonpos hn] at he
      right; linarith

end ParetoPeeling.HigherDim
