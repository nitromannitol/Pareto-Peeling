import ParetoPeeling.Steps.Sec3.HammersleyStationaryWindowGrowth

/-! # Counts of chronological event windows

A suffix of a coupled chronological event list counts the points in its
corresponding planar time window.
-/

open Set MeasureTheory ProbabilityTheory Filter Topology
namespace ParetoPeeling

/-- Splitting a planar rectangle at an intermediate time gives two disjoint
rectangles. -/
theorem planarCoordinateSet_Ioc_time_union (a b c l r : ℝ) (hab : a ≤ b) (hbc : b ≤ c) :
    planarCoordinateSet (Ioc a c) (Ioc l r) =
      planarCoordinateSet (Ioc a b) (Ioc l r) ∪ planarCoordinateSet (Ioc b c) (Ioc l r) := by
  ext z
  simp only [planarCoordinateSet, Set.mem_setOf_eq, Set.mem_union, Set.mem_Ioc]
  constructor
  · rintro ⟨⟨ha, hc⟩, hr⟩
    by_cases hb : z 0 ≤ b
    · exact Or.inl ⟨⟨ha, hb⟩, hr⟩
    · exact Or.inr ⟨⟨lt_of_not_ge hb, hc⟩, hr⟩
  · rintro (⟨⟨ha, hb⟩, hr⟩ | ⟨⟨hb, hc⟩, hr⟩)
    · exact ⟨⟨ha, hb.trans hbc⟩, hr⟩
    · exact ⟨⟨hab.trans_lt hb, hc⟩, hr⟩

/-- A finite rectangle count is additive over adjacent time windows. -/
theorem planarCoordinateSet_Ioc_time_count (Z : Set Plane) (a b c l r : ℝ)
    (hab : a ≤ b) (hbc : b ≤ c)
    (h₁ : (Z ∩ planarCoordinateSet (Ioc a b) (Ioc l r)).Finite)
    (h₂ : (Z ∩ planarCoordinateSet (Ioc b c) (Ioc l r)).Finite) :
    (Z ∩ planarCoordinateSet (Ioc a c) (Ioc l r)).encard.toNat =
      (Z ∩ planarCoordinateSet (Ioc a b) (Ioc l r)).encard.toNat +
        (Z ∩ planarCoordinateSet (Ioc b c) (Ioc l r)).encard.toNat := by
  have hd : Disjoint (Z ∩ planarCoordinateSet (Ioc a b) (Ioc l r))
      (Z ∩ planarCoordinateSet (Ioc b c) (Ioc l r)) := by
    apply Set.disjoint_left.mpr
    intro z hz₁ hz₂
    simp only [Set.mem_inter_iff, planarCoordinateSet, Set.mem_setOf_eq, Set.mem_Ioc] at hz₁ hz₂
    linarith [hz₁.2.1.2, hz₂.2.1.1]
  rw [planarCoordinateSet_Ioc_time_union a b c l r hab hbc, Set.inter_union_distrib_left,
    Set.encard_union_eq hd, ENat.toNat_add (Set.encard_ne_top_iff.mpr h₁)
      (Set.encard_ne_top_iff.mpr h₂)]

/-- The suffix of the later coupled event list has exactly the number of
planar points in its time window. -/
theorem hammersleyCoupledCloudEvents_suffix_length
    (Z : Set Plane) (t u γ δ R : ℝ) (ht : 0 ≤ t) (htu : t ≤ u)
    (hγ : 0 < γ) (hγδ : γ ≤ δ) (hR : 0 ≤ R)
    (hcoord : ∀ x ∈ Z, ∀ y ∈ Z, x 0 = y 0 → x = y)
    (hE₁ : HammersleyUpdatesLeftFinite (hammersleyCoupledPoissonEvents Z t γ δ))
    (hE₂ : HammersleyUpdatesLeftFinite (hammersleyCoupledPoissonEvents Z u γ δ))
    (ht₁ : ∀ p ∈ hammersleyCoupledPoissonEvents Z t γ δ,
      ∀ q ∈ hammersleyCoupledPoissonEvents Z t γ δ, p.1 = q.1 → p = q)
    (ht₂ : ∀ p ∈ hammersleyCoupledPoissonEvents Z u γ δ,
      ∀ q ∈ hammersleyCoupledPoissonEvents Z u γ δ, p.1 = q.1 → p = q)
    (hfin₁ : (Z ∩ planarCoordinateSet (Ioc 0 t) (Ioc (-(1 / γ)) R)).Finite)
    (hfin₂ : (Z ∩ planarCoordinateSet (Ioc t u) (Ioc (-(1 / γ)) R)).Finite)
    (tail : List (HammersleyCoupledEvent ℝ))
    (htail : hammersleyCoupledCloudEvents (hammersleyCoupledPoissonEvents Z t γ δ) hE₁ ht₁ R ++ tail =
      hammersleyCoupledCloudEvents (hammersleyCoupledPoissonEvents Z u γ δ) hE₂ ht₂ R) :
    tail.length = (Z ∩ planarCoordinateSet (Ioc t u) (Ioc (-(1 / γ)) R)).encard.toNat := by
  have hlen := congrArg List.length htail
  simp only [List.length_append] at hlen
  rw [hammersleyCoupledCloudEvents_length Z t γ δ R hγ hγδ hR hcoord hE₁ ht₁,
    hammersleyCoupledCloudEvents_length Z u γ δ R hγ hγδ hR hcoord hE₂ ht₂,
    planarCoordinateSet_Ioc_time_count Z 0 t u (-(1 / γ)) R ht htu hfin₁ hfin₂] at hlen
  omega

/-- A short time-window rectangle splits into an update rectangle and its
fixed sink rectangle. -/
theorem planarCoordinateSet_Ioc_space_count (Z : Set Plane) (t u l R : ℝ)
    (hl : l ≤ 0) (hR : 0 ≤ R)
    (hU : (Z ∩ planarCoordinateSet (Ioc t u) (Ioc 0 R)).Finite)
    (hS : (Z ∩ planarCoordinateSet (Ioc t u) (Ioc l 0)).Finite) :
    (Z ∩ planarCoordinateSet (Ioc t u) (Ioc l R)).encard.toNat =
      (Z ∩ planarCoordinateSet (Ioc t u) (Ioc 0 R)).encard.toNat +
        (Z ∩ planarCoordinateSet (Ioc t u) (Ioc l 0)).encard.toNat := by
  have hsplit : planarCoordinateSet (Ioc t u) (Ioc l R) =
      planarCoordinateSet (Ioc t u) (Ioc 0 R) ∪ planarCoordinateSet (Ioc t u) (Ioc l 0) := by
    ext z
    simp only [planarCoordinateSet, Set.mem_setOf_eq, Set.mem_union, Set.mem_Ioc]
    constructor
    · rintro ⟨ht, hlo, hhi⟩
      by_cases h : 0 < z 1
      · exact Or.inl ⟨ht, h, hhi⟩
      · exact Or.inr ⟨ht, hlo, le_of_not_gt h⟩
    · rintro (⟨ht, hlo, hhi⟩ | ⟨ht, hlo, hhi⟩)
      · exact ⟨ht, hl.trans_lt hlo, hhi⟩
      · exact ⟨ht, hlo, hhi.trans hR⟩
  have hd : Disjoint (Z ∩ planarCoordinateSet (Ioc t u) (Ioc 0 R))
      (Z ∩ planarCoordinateSet (Ioc t u) (Ioc l 0)) := by
    apply Set.disjoint_left.mpr
    intro z hz₁ hz₂
    simp only [Set.mem_inter_iff, planarCoordinateSet, Set.mem_setOf_eq, Set.mem_Ioc] at hz₁ hz₂
    linarith [hz₁.2.2.1, hz₂.2.2.2]
  rw [hsplit, Set.inter_union_distrib_left, Set.encard_union_eq hd,
    ENat.toNat_add (Set.encard_ne_top_iff.mpr hU) (Set.encard_ne_top_iff.mpr hS)]

/-- At the start of a short later time window, stationary particles
outnumber the window's coupled events by any fixed amount on large rays. -/
theorem IsPoissonPointProcess.ae_stationary_counts_dominate_event_window
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : Ω → Set Plane}
    (hZ : IsPoissonPointProcess P Z volume) (t s γ δ : ℝ)
    (ht : 0 < t) (hs : 0 ≤ s) (hsγ : s < γ) (hγ : 0 < γ) (hγδ : γ ≤ δ) :
    ∀ᵐ ω ∂P, ∀ K : ℕ, ∀ᶠ n : ℕ in atTop,
      ∀ (hA : HammersleyLeftFinite (hammersleyPoissonSources (Z ω) γ))
        (_hB : HammersleyLeftFinite (hammersleyPoissonSources (Z ω) δ))
        (hE₁ : HammersleyUpdatesLeftFinite (hammersleyCoupledPoissonEvents (Z ω) t γ δ))
        (hE₂ : HammersleyUpdatesLeftFinite (hammersleyCoupledPoissonEvents (Z ω) (t + s) γ δ))
        (ht₁ : ∀ p ∈ hammersleyCoupledPoissonEvents (Z ω) t γ δ,
          ∀ q ∈ hammersleyCoupledPoissonEvents (Z ω) t γ δ, p.1 = q.1 → p = q)
        (ht₂ : ∀ p ∈ hammersleyCoupledPoissonEvents (Z ω) (t + s) γ δ,
          ∀ q ∈ hammersleyCoupledPoissonEvents (Z ω) (t + s) γ δ, p.1 = q.1 → p = q)
        (tail : List (HammersleyCoupledEvent ℝ)),
        hammersleyCoupledCloudEvents (hammersleyCoupledPoissonEvents (Z ω) t γ δ) hE₁ ht₁ ((n : ℝ) + 1) ++ tail =
          hammersleyCoupledCloudEvents (hammersleyCoupledPoissonEvents (Z ω) (t + s) γ δ) hE₂ ht₂ ((n : ℝ) + 1) →
        tail.length + K < (hammersleyCoupledCloudLower (hammersleyPoissonSources (Z ω) γ) hA
          (hammersleyCoupledPoissonEvents (Z ω) t γ δ) hE₁ ht₁ ((n : ℝ) + 1)).card := by
  have hdom := hZ.ae_stationary_counts_dominate_window t s γ δ ht hs hsγ hγ hγδ
  have hcoord := prop31NoTiesStep_holds Ω P Z volume hZ (by
    intro K hK
    refine ⟨1, fun B hB hBK => ?_⟩
    simp)
  have hfin (a b l r : ℝ) : ∀ᵐ ω ∂P,
      (Z ω ∩ planarCoordinateSet (Ioc a b) (Ioc l r)).Finite := by
    apply hZ.ae_finite_inter
    · exact measurableSet_planarCoordinateSet measurableSet_Ioc measurableSet_Ioc
    · rw [volume_planarCoordinateSet_Ioc]
      finiteness
  have h₁ (n : ℕ) := hfin 0 t (-(1 / γ)) ((n : ℝ) + 1)
  have h₂ (n : ℕ) := hfin t (t + s) (-(1 / γ)) ((n : ℝ) + 1)
  have hU (n : ℕ) := hfin t (t + s) 0 ((n : ℝ) + 1)
  have hS := hfin t (t + s) (-(1 / γ)) 0
  filter_upwards [hdom, hcoord, ae_all_iff.2 h₁, ae_all_iff.2 h₂,
    ae_all_iff.2 hU, hS] with ω hdomω hcoordω h₁ω h₂ω hUω hSω
  have htcoord : ∀ x ∈ Z ω, ∀ y ∈ Z ω, x 0 = y 0 → x = y :=
    fun x hx y hy he => hcoordω x hx y hy (Or.inl he)
  intro K
  let sinkCount := (Z ω ∩ planarCoordinateSet (Ioc t (t + s)) (Ioc (-(1 / γ)) 0)).encard.toNat
  filter_upwards [hdomω (sinkCount + K)] with n hn
  intro hA hB hE₁ hE₂ ht₁ ht₂ tail htail
  have hlen := hammersleyCoupledCloudEvents_suffix_length (Z ω) t (t + s) γ δ ((n : ℝ) + 1)
    ht.le (by linarith) hγ hγδ (by positivity) htcoord hE₁ hE₂ ht₁ ht₂ (h₁ω n) (h₂ω n) tail htail
  rw [planarCoordinateSet_Ioc_space_count (Z ω) t (t + s) (-(1 / γ)) ((n : ℝ) + 1)
    (neg_nonpos.mpr (one_div_nonneg.mpr hγ.le)) (by positivity) (hUω n) hSω] at hlen
  have hcount := hn hA hB hE₁ ht₁
  dsimp only [sinkCount] at hcount
  omega

end ParetoPeeling
