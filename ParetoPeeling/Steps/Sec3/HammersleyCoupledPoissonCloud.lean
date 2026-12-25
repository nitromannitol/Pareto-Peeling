import ParetoPeeling.Steps.Sec3.HammersleyPoissonCloud
import ParetoPeeling.Steps.Sec3.HammersleySinkSpaceTime

/-! # A common cloud for thinned Hammersley sinks

A planar Poisson cloud supplies ordinary updates from the positive quadrant,
shared sinks from one negative spatial strip, and removed sinks from the
adjacent strip. The two sink types receive spatial marks `-1` and `-2`.
-/

open Set MeasureTheory Filter
namespace ParetoPeeling

/-- Updates keep their spatial location; shared and removed sink strips are
marked `-1` and `-2` respectively. -/
noncomputable def hammersleyCoupledCloudMark (δ : ℝ) (z : Plane) : ℝ × ℝ :=
  (z 0, if z 1 ≤ -(1 / δ) then -2 else if z 1 ≤ 0 then -1 else z 1)

/-- Common finite-time event cloud with two kinds of sinks. -/
def hammersleyCoupledPoissonEvents (Z : Set Plane) (T γ δ : ℝ) : Set (ℝ × ℝ) :=
  hammersleyCoupledCloudMark δ ''
    (Z ∩ {z | 0 < z 0 ∧ z 0 ≤ T ∧ -(1 / γ) < z 1})

/-- Almost surely, the common event cloud is locally finite to the left and
has no simultaneous events. -/
theorem poisson_hammersleyCoupledEvents_regular {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (Z : Ω → Set Plane) (hZ : IsPoissonPointProcess P Z volume)
    (T γ δ : ℝ) (hδ : 0 < δ) :
    ∀ᵐ ω ∂P, HammersleyUpdatesLeftFinite (hammersleyCoupledPoissonEvents (Z ω) T γ δ) ∧
      ∀ p ∈ hammersleyCoupledPoissonEvents (Z ω) T γ δ,
        ∀ q ∈ hammersleyCoupledPoissonEvents (Z ω) T γ δ, p.1 = q.1 → p = q := by
  have hfinite : ∀ n : ℕ, ∀ᵐ ω ∂P,
      (Z ω ∩ rect (pt 0 (-(1 / γ))) (pt T n)).Finite := by
    intro n
    exact hZ.ae_finite_inter (isClosed_rect _ _).measurableSet
      (isCompact_rect _ _).measure_lt_top
  have hties := prop31NoTiesStep_holds Ω P Z volume hZ (by
    intro K hK
    refine ⟨1, fun B hB hBK => ?_⟩
    simp)
  filter_upwards [ae_all_iff.2 hfinite, hties] with ω hω hcoord
  constructor
  · intro r
    obtain ⟨n, hn⟩ := exists_nat_ge r
    apply ((hω n).image (hammersleyCoupledCloudMark δ)).subset
    intro p hp
    obtain ⟨⟨z, ⟨hz, hz0, hzT, hzlo⟩, rfl⟩, hpr⟩ := hp
    refine ⟨z, ⟨hz, ?_⟩, rfl⟩
    simp only [rect, pt_zero, pt_one, Set.mem_setOf_eq]
    refine ⟨hz0.le, hzT, hzlo.le, ?_⟩
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    change (if z 1 ≤ -(1 / δ) then -2 else if z 1 ≤ 0 then -1 else z 1) ≤ r at hpr
    by_cases h1 : z 1 ≤ -(1 / δ)
    · have hneg : -(1 / δ) < 0 := neg_lt_zero.mpr (one_div_pos.mpr hδ)
      exact (h1.trans (le_of_lt hneg)).trans hn0
    · by_cases h2 : z 1 ≤ 0
      · exact h2.trans hn0
      · simp only [h1, h2, if_false] at hpr
        exact hpr.trans hn
  · intro p hp q hq hpq
    obtain ⟨x, ⟨hx, _⟩, rfl⟩ := hp
    obtain ⟨y, ⟨hy, _⟩, rfl⟩ := hq
    have hxy : x = y := hcoord x hx y hy (Or.inl hpq)
    rw [hxy]

end ParetoPeeling
