import ParetoPeeling.Steps.Sec3.HammersleySpaceTime
import ParetoPeeling.Steps.Sec3.PlanarHammersley
import ParetoPeeling.Proofs.Sec3.LongestChain

/-! # Poisson clouds for Hammersley evolutions

A planar Poisson cloud restricted to a finite time interval and a spatial
half-line satisfies the deterministic hypotheses for the particle evolution.
-/

open Set Filter MeasureTheory

namespace ParetoPeeling

/-- Updates in a finite time interval and the nonnegative spatial half-line,
represented as pairs of time and space coordinates. -/
def hammersleyPoissonUpdates (Z : Set Plane) (T : ℝ) : Set (ℝ × ℝ) :=
  planarOrderEmbedding '' (Z ∩ {p | 0 ≤ p 0 ∧ p 0 ≤ T ∧ 0 ≤ p 1})

/-- A unit-intensity planar Poisson cloud almost surely gives a left-finite
update cloud with distinct update times on every finite time interval. -/
theorem poisson_hammersleyUpdates_regular {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (Z : Ω → Set Plane) (hZ : IsPoissonPointProcess P Z volume) (T : ℝ) :
    ∀ᵐ ω ∂P, HammersleyUpdatesLeftFinite (hammersleyPoissonUpdates (Z ω) T) ∧
      ∀ p ∈ hammersleyPoissonUpdates (Z ω) T,
        ∀ q ∈ hammersleyPoissonUpdates (Z ω) T, p.1 = q.1 → p = q := by
  have hfinite : ∀ n : ℕ, ∀ᵐ ω ∂P, (Z ω ∩ rect 0 (pt T n)).Finite := by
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
    apply ((hω n).image planarOrderEmbedding).subset
    intro p hp
    obtain ⟨⟨z, ⟨hz, hz'⟩, rfl⟩, hpr⟩ := hp
    refine ⟨z, ⟨hz, ?_⟩, rfl⟩
    simp only [rect, PiLp.zero_apply, pt_zero, pt_one, Set.mem_setOf_eq]
    exact ⟨hz'.1, hz'.2.1, hz'.2.2, hpr.trans hn⟩
  · intro p hp q hq hpq
    obtain ⟨x, ⟨hx, _⟩, rfl⟩ := hp
    obtain ⟨y, ⟨hy, _⟩, rfl⟩ := hq
    have hxy : x = y := hcoord x hx y hy (Or.inl hpq)
    rw [hxy]

/-- With no coordinate ties, the particles below a spatial cutoff represent
the longest chain of the corresponding rectangular cloud. -/
theorem longestChain_rect_eq_hammersleyCloudTruncated
    (Z : Set Plane) (T r : ℝ) (hA : HammersleyLeftFinite (∅ : Set ℝ))
    (hcoord : ∀ x ∈ Z, ∀ y ∈ Z, (x 0 = y 0 ∨ x 1 = y 1) → x = y)
    (hE : HammersleyUpdatesLeftFinite (hammersleyPoissonUpdates Z T))
    (hties : ∀ p ∈ hammersleyPoissonUpdates Z T,
      ∀ q ∈ hammersleyPoissonUpdates Z T, p.1 = q.1 → p = q) :
    longestChain (Z ∩ rect 0 (pt T r)) =
      ((hammersleyCloudTruncated ∅ hA (hammersleyPoissonUpdates Z T) hE hties r).card : ℕ∞) := by
  classical
  let E := hammersleyPoissonUpdates Z T
  let L := hammersleyOrderedUpdates E hE hties r
  have ht : L.Pairwise (fun p q => p.1 < q.1) := pairwise_hammersleyOrderedUpdates E hE hties r
  have hnodup : L.Nodup := ht.imp (fun hpq he => (ne_of_lt hpq) (congrArg Prod.fst he))
  have hs : (L.map Prod.snd).Nodup := by
    apply (List.nodup_map_iff_inj_on hnodup).mpr
    intro p hp q hq he
    have hpE : p ∈ E := ((mem_hammersleyOrderedUpdates E hE hties r p).mp hp).1
    have hqE : q ∈ E := ((mem_hammersleyOrderedUpdates E hE hties r q).mp hq).1
    obtain ⟨x, ⟨hx, _⟩, rfl⟩ := hpE
    obtain ⟨y, ⟨hy, _⟩, rfl⟩ := hqE
    have hxy : x = y := hcoord x hx y hy (Or.inr he)
    rw [hxy]
  have hset : planarOrderEmbedding '' (Z ∩ rect 0 (pt T r)) = {p | p ∈ L} := by
    ext p
    simp only [Set.mem_image, Set.mem_inter_iff, rect, PiLp.zero_apply, pt_zero, pt_one,
      Set.mem_setOf_eq, L, mem_hammersleyOrderedUpdates, E, hammersleyPoissonUpdates]
    constructor
    · rintro ⟨x, ⟨hx, h0, hT, h1, hr⟩, rfl⟩
      exact ⟨⟨x, ⟨hx, h0, hT, h1⟩, rfl⟩, hr⟩
    · rintro ⟨⟨x, ⟨hx, h0, hT, h1⟩, rfl⟩, hr⟩
      exact ⟨x, ⟨hx, h0, hT, h1, hr⟩, rfl⟩
  have heq := chainHeight_eq_hammersleyEvolve_card L ht hs
  rw [longestChain_eq_chainHeight,
    ← Set.chainHeight_eq_of_relEmbedding _ planarOrderEmbedding, hset, heq]
  have hzero : (hA r).toFinset = ∅ := by
    ext x
    simp
  simp only [hammersleyCloudTruncated, hzero, L, E]

/-- Almost surely, the Poisson particle evolution represents all rectangular
longest-chain lengths at a fixed time. -/
theorem poisson_longestChain_eq_hammersleyCloudTruncated
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (Z : Ω → Set Plane)
    (hZ : IsPoissonPointProcess P Z volume) (T : ℝ)
    (hA : HammersleyLeftFinite (∅ : Set ℝ)) :
    ∀ᵐ ω ∂P, ∃ (hE : HammersleyUpdatesLeftFinite (hammersleyPoissonUpdates (Z ω) T))
      (hties : ∀ p ∈ hammersleyPoissonUpdates (Z ω) T,
        ∀ q ∈ hammersleyPoissonUpdates (Z ω) T, p.1 = q.1 → p = q),
      ∀ r : ℝ, longestChain (Z ω ∩ rect 0 (pt T r)) =
        ((hammersleyCloudTruncated ∅ hA (hammersleyPoissonUpdates (Z ω) T) hE hties r).card : ℕ∞) := by
  have hcoord := prop31NoTiesStep_holds Ω P Z volume hZ (by
    intro K hK
    refine ⟨1, fun B hB hBK => ?_⟩
    simp)
  filter_upwards [poisson_hammersleyUpdates_regular P Z hZ T, hcoord] with ω hregular hties
  exact ⟨hregular.1, hregular.2, fun r =>
    longestChain_rect_eq_hammersleyCloudTruncated (Z ω) T r hA hties hregular.1 hregular.2⟩

end ParetoPeeling
