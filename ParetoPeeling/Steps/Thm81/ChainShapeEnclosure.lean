import ParetoPeeling.Steps.Thm81.Chains
import ParetoPeeling.Steps.Thm81.DirectionalMonotonicity

/-! # Deterministic helpers for enclosing moving cone intervals

Sup-norm triangle inequalities, the axis direction of a signed cone, a sup-norm ball around a
point of the cone axis lying in the cone, and translation and monotonicity of longest cone
chains. These are the geometric inputs of the uniform-in-base chain bounds used for the cone-gap
upper test and the lower viscosity test (for the half-relaxed
limits). -/

open Set MeasureTheory

namespace ParetoPeeling.HigherDim

/-- The triangle inequality for the supremum norm on `Space d`. -/
theorem linfNorm_add_le' {d : ℕ} (x y : Space d) :
    linfNorm (x + y) ≤ linfNorm x + linfNorm y := by
  simpa [linfNorm] using norm_add_le (WithLp.ofLp x) (WithLp.ofLp y)

/-- The supremum norm of a difference is at most the sum of the norms. -/
theorem linfNorm_sub_le' {d : ℕ} (x y : Space d) :
    linfNorm (x - y) ≤ linfNorm x + linfNorm y := by
  have hneg : linfNorm (-y) = linfNorm y := by simp [linfNorm]
  rw [sub_eq_add_neg]
  exact (linfNorm_add_le' x (-y)).trans (by rw [hneg])

/-- A coordinate bound by a nonnegative constant bounds the supremum norm. -/
theorem linfNorm_le_of_forall_abs_le {d : ℕ} {x : Space d} {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ j, |x j| ≤ r) : linfNorm x ≤ r := by
  unfold linfNorm
  exact (pi_norm_le_iff_of_nonneg hr).2 fun j => by simpa [Real.norm_eq_abs] using h j

/-- The unit vector along the axis `k` of the signed cone `(k, s)`, with the sign of the cone. -/
noncomputable def unitDir {d : ℕ} (k : Fin d) (s : Bool) : Space d :=
  WithLp.toLp 2 (fun j => if j = k then (if s then (1 : ℝ) else -1) else 0)

/-- A sup-norm ball of radius `κ / 2` around `κ • unitDir k s` lies in the signed cone. -/
theorem mem_linfCone_of_linfNorm_sub_lt {d : ℕ} (k : Fin d) (s : Bool) {κ : ℝ} (hκ : 0 < κ)
    {w : Space d} (hw : linfNorm (w - κ • unitDir k s) < κ / 2) : w ∈ linfCone k s := by
  have hu : ∀ j, |(w - κ • unitDir k s) j| < κ / 2 := fun j =>
    lt_of_le_of_lt (abs_coordinate_le_linfNorm _ j) hw
  have hkey : ∀ j, j ≠ k → |w j| < κ / 2 := by
    intro j hj
    have h1 : (w - κ • unitDir k s) j = w j := by simp [unitDir, hj]
    have h2 := hu j
    rwa [h1] at h2
  cases s with
  | true =>
    have hk : |w k - κ| < κ / 2 := by
      have h1 : (w - κ • unitDir k true) k = w k - κ := by simp [unitDir]
      have h2 := hu k
      rwa [h1] at h2
    have hwk : κ / 2 < w k := by
      have := (abs_sub_lt_iff.1 hk).2
      linarith
    have hlin : linfNorm w = w k := by
      apply le_antisymm
      · refine linfNorm_le_of_forall_abs_le (r := w k) (by linarith) ?_
        intro j
        by_cases hj : j = k
        · subst hj
          rw [abs_of_pos (by linarith)]
        · have := hkey j hj
          linarith
      · exact (le_abs_self _).trans (abs_coordinate_le_linfNorm w k)
    show (if true then w k else -w k) = linfNorm w
    simp [hlin]
  | false =>
    have hk : |w k + κ| < κ / 2 := by
      have h1 : (w - κ • unitDir k false) k = w k + κ := by simp [unitDir]
      have h2 := hu k
      rwa [h1] at h2
    have hwk : w k < -κ / 2 := by
      have := (abs_lt.1 hk).2
      linarith
    have hlin : linfNorm w = -w k := by
      apply le_antisymm
      · apply linfNorm_le_of_forall_abs_le (by linarith)
        intro j
        by_cases hj : j = k
        · subst hj
          rw [abs_of_neg (by linarith)]
        · have := hkey j hj
          linarith
      · exact (neg_le_abs (w k)).trans (abs_coordinate_le_linfNorm w k)
    show (if false then w k else -w k) = linfNorm w
    simp [hlin]

/-- Translating the cloud and the interval together keeps the longest chain. The translated
interval is taken as a preimage, so the statement applies to recentered intervals. -/
theorem coneLongestChain_sub_image_inter {d : ℕ} (k : Fin d) (s : Bool) (X I : Set (Space d))
    (a : Space d) :
    coneLongestChain (linfCone k s) ((fun z : Space d => z - a) '' X ∩ I) =
      coneLongestChain (linfCone k s) (X ∩ (fun z : Space d => z - a) ⁻¹' I) := by
  have hset : (fun z : Space d => z - a) '' X ∩ I =
      (fun z : Space d => z - a) '' (X ∩ (fun z : Space d => z - a) ⁻¹' I) :=
    (Set.image_inter_preimage _ _ _).symm
  rw [hset]
  have hfun : (fun z : Space d => z - a) = fun x => -a + x :=
    funext fun z => (neg_add_eq_sub a z).symm
  rw [hfun]
  exact coneLongestChain_translate _ _ _

/-- Longest cone chains are monotone in the set. -/
theorem coneLongestChain_mono_set {d : ℕ} (K : Set (Space d)) {A B : Set (Space d)}
    (h : A ⊆ B) : coneLongestChain K A ≤ coneLongestChain K B := by
  simp only [coneLongestChain_eq_chainHeight]
  exact Set.chainHeight_mono _ _ _ h

end ParetoPeeling.HigherDim
