import ParetoPeeling.Infra.Comparison

/-! # Global doubled-variable maxima -/

open Set Metric
open scoped Topology

namespace ParetoPeeling

/-- A bounded positive region has a compact neighborhood with any prescribed
finite buffer radius. -/
theorem exists_compact_buffer {a : Plane → ℝ}
    (ha : Bornology.IsBounded {x | 0 < a x}) (r : ℝ) :
    ∃ K : Set Plane, IsCompact K ∧
      ∀ x, 0 < a x → Metric.closedBall x r ⊆ K := by
  obtain ⟨R, hR⟩ := ha.subset_closedBall (0 : Plane)
  refine ⟨Metric.closedBall 0 (R + r), isCompact_closedBall 0 (R + r), ?_⟩
  intro x hx z hz
  have hxR := hR hx
  rw [Metric.mem_closedBall] at hxR hz ⊢
  have ht := dist_triangle z x 0
  linarith

/-- A positive doubled-variable maximum exists globally when the positive
region of the upper function has a uniform compact buffer. The quadratic
penalty excludes any second coordinate outside that compact set. -/
theorem exists_global_doubled_maximum {a b : Plane → ℝ} {K : Set Plane}
    {lam t A r : ℝ} {x₀ : Plane} (hK : IsCompact K)
    (ha : UpperSemicontinuousOn a K) (hb : Continuous b)
    (hb0 : ∀ x, 0 ≤ b x) (hA : ∀ x, a x ≤ A)
    (hlam : 0 ≤ lam) (ht : 0 ≤ t) (hr : 0 < r)
    (hbuffer : ∀ x, 0 < a x → Metric.closedBall x r ⊆ K)
    (hpenalty : A ≤ t / 2 * r ^ 2)
    (hgap : 0 < a x₀ - lam * b x₀) :
    ∃ x y : Plane, x ∈ K ∧ y ∈ K ∧
      0 < a x - lam * b y - t / 2 * ‖x - y‖ ^ 2 ∧
      ∀ x' y' : Plane,
        a x' - lam * b y' - t / 2 * ‖x' - y'‖ ^ 2 ≤
          a x - lam * b y - t / 2 * ‖x - y‖ ^ 2 := by
  have hax₀ : 0 < a x₀ := by nlinarith [mul_nonneg hlam (hb0 x₀)]
  have hx₀K : x₀ ∈ K := hbuffer x₀ hax₀ (Metric.mem_closedBall_self hr.le)
  let Φ : Plane × Plane → ℝ := fun z => a z.1 - lam * b z.2 - t / 2 * ‖z.1 - z.2‖ ^ 2
  have hΦ : UpperSemicontinuousOn Φ (K ×ˢ K) := by
    apply upperSemicontinuousOn_doubling ha
      ((continuous_const.mul hb).lowerSemicontinuous.lowerSemicontinuousOn K)
    fun_prop
  have hne : (K ×ˢ K).Nonempty := ⟨(x₀, x₀), ⟨hx₀K, hx₀K⟩⟩
  obtain ⟨z, hz, hmax⟩ := hΦ.exists_isMaxOn hne (hK.prod hK)
  have hmax' : ∀ x ∈ K, ∀ y ∈ K, Φ (x, y) ≤ Φ z := fun x hx y hy =>
    isMaxOn_iff.1 hmax (x, y) ⟨hx, hy⟩
  have hpos : 0 < Φ z := by
    have h := hmax' x₀ hx₀K x₀ hx₀K
    have hdiag : Φ (x₀, x₀) = a x₀ - lam * b x₀ := by simp [Φ]
    rw [hdiag] at h
    exact hgap.trans_le h
  refine ⟨z.1, z.2, hz.1, hz.2, hpos, ?_⟩
  intro x y
  by_cases hx : 0 < a x
  · have hxK : x ∈ K := hbuffer x hx (Metric.mem_closedBall_self hr.le)
    by_cases hyK : y ∈ K
    · exact hmax' x hxK y hyK
    · have hy : r < ‖x - y‖ := by
        have hn : y ∉ Metric.closedBall x r := fun h => hyK (hbuffer x hx h)
        rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev] at hn
        exact lt_of_not_ge hn
      have hq : A ≤ t / 2 * ‖x - y‖ ^ 2 := by
        have hn : 0 ≤ ‖x - y‖ := norm_nonneg _
        have hs : r ^ 2 ≤ ‖x - y‖ ^ 2 := by nlinarith
        exact hpenalty.trans (mul_le_mul_of_nonneg_left hs (by positivity))
      have hnonpos : Φ (x, y) ≤ 0 := by
        dsimp [Φ]
        nlinarith [hA x, mul_nonneg hlam (hb0 y)]
      exact hnonpos.trans hpos.le
  · have hnonpos : Φ (x, y) ≤ 0 := by
      dsimp [Φ]
      have : a x ≤ 0 := le_of_not_gt hx
      nlinarith [mul_nonneg hlam (hb0 y), mul_nonneg (show 0 ≤ t / 2 by positivity)
        (sq_nonneg ‖x - y‖)]
    exact hnonpos.trans hpos.le

/-- A positive diagonal gap localizes the first contact in a superlevel set;
the quadratic penalty bounds the separation of the two contacts. -/
theorem doubled_maximum_localization {a b : Plane → ℝ} {x₀ x y : Plane}
    {lam t A r d : ℝ} (hlam : 0 ≤ lam) (ht : 0 ≤ t) (hr : 0 ≤ r)
    (hd : 0 ≤ d) (hb : ∀ z, 0 ≤ b z) (hA : ∀ z, a z ≤ A)
    (hpenalty : A ≤ t / 2 * r ^ 2) (hgap : d < a x₀ - lam * b x₀)
    (hmax : ∀ x' y' : Plane,
      a x' - lam * b y' - t / 2 * ‖x' - y'‖ ^ 2 ≤
        a x - lam * b y - t / 2 * ‖x - y‖ ^ 2) :
    d < a x ∧ dist x y < r := by
  have hval : d < a x - lam * b y - t / 2 * ‖x - y‖ ^ 2 := by
    have h := hmax x₀ x₀
    simp only [sub_self, norm_zero, zero_pow (by norm_num : (2 : ℕ) ≠ 0), mul_zero, sub_zero] at h
    exact hgap.trans_le h
  have hnonneg : 0 ≤ lam * b y := mul_nonneg hlam (hb y)
  have hquad : 0 ≤ t / 2 * ‖x - y‖ ^ 2 := by positivity
  constructor
  · linarith
  · rw [dist_eq_norm]
    by_contra h
    have hge : r ≤ ‖x - y‖ := le_of_not_gt h
    have hs : r ^ 2 ≤ ‖x - y‖ ^ 2 := by nlinarith [norm_nonneg (x - y)]
    have hh := hpenalty.trans (mul_le_mul_of_nonneg_left hs (show 0 ≤ t / 2 by positivity))
    nlinarith [hA x]

/-- Global existence of a positive doubled-variable maximum when the positive
region of the upper function is bounded. -/
theorem exists_global_doubled_maximum_of_bounded_positive {a b : Plane → ℝ}
    {lam t A r : ℝ} {x₀ : Plane} (ha : UpperSemicontinuous a)
    (hab : Bornology.IsBounded {x | 0 < a x}) (hb : Continuous b)
    (hb0 : ∀ x, 0 ≤ b x) (hA : ∀ x, a x ≤ A)
    (hlam : 0 ≤ lam) (ht : 0 ≤ t) (hr : 0 < r)
    (hpenalty : A ≤ t / 2 * r ^ 2) (hgap : 0 < a x₀ - lam * b x₀) :
    ∃ x y : Plane, 0 < a x - lam * b y - t / 2 * ‖x - y‖ ^ 2 ∧
      ∀ x' y' : Plane,
        a x' - lam * b y' - t / 2 * ‖x' - y'‖ ^ 2 ≤
          a x - lam * b y - t / 2 * ‖x - y‖ ^ 2 := by
  obtain ⟨K, hK, hbuffer⟩ := exists_compact_buffer hab r
  obtain ⟨x, y, _, _, hpos, hmax⟩ := exists_global_doubled_maximum hK
    (ha.upperSemicontinuousOn K) hb hb0 hA hlam ht hr hbuffer hpenalty hgap
  exact ⟨x, y, hpos, hmax⟩

end ParetoPeeling
