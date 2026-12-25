import ParetoPeeling.Steps.Sec3.HammersleySpatialCountGrowth

/-! # Counts of coupled Hammersley events

The length of a coupled chronological list is the count of planar points in
the corresponding update-and-sink strip.
-/

open Set MeasureTheory ProbabilityTheory Filter Topology
namespace ParetoPeeling

/-- At a nonnegative cutoff, coupled events correspond bijectively to planar
points in the full update-and-sink rectangle. -/
theorem hammersleyCoupledCloudEvents_length
    (Z : Set Plane) (T γ δ R : ℝ) (hγ : 0 < γ) (hγδ : γ ≤ δ) (hR : 0 ≤ R)
    (hcoord : ∀ x ∈ Z, ∀ y ∈ Z, x 0 = y 0 → x = y)
    (hE : HammersleyUpdatesLeftFinite (hammersleyCoupledPoissonEvents Z T γ δ))
    (hties : ∀ p ∈ hammersleyCoupledPoissonEvents Z T γ δ,
      ∀ q ∈ hammersleyCoupledPoissonEvents Z T γ δ, p.1 = q.1 → p = q) :
    (hammersleyCoupledCloudEvents (hammersleyCoupledPoissonEvents Z T γ δ) hE hties R).length =
      (Z ∩ planarCoordinateSet (Ioc 0 T) (Ioc (-(1 / γ)) R)).encard.toNat := by
  classical
  let E := hammersleyCoupledPoissonEvents Z T γ δ
  let L := hammersleyOrderedUpdates E hE hties R
  have hnodup : L.Nodup := (pairwise_hammersleyOrderedUpdates E hE hties R).imp
    (fun hpq he => (ne_of_lt hpq) (congrArg Prod.fst he))
  have hδ : 0 < δ := hγ.trans_le hγδ
  have hneg : -(1 / δ) < 0 := neg_lt_zero.mpr (one_div_pos.mpr hδ)
  have hset : {p | p ∈ L} = hammersleyCoupledCloudMark δ ''
      (Z ∩ planarCoordinateSet (Ioc 0 T) (Ioc (-(1 / γ)) R)) := by
    ext p
    simp only [Set.mem_setOf_eq, L, mem_hammersleyOrderedUpdates, E,
      hammersleyCoupledPoissonEvents, Set.mem_image, Set.mem_inter_iff,
      planarCoordinateSet, Set.mem_Ioc]
    constructor
    · rintro ⟨⟨z, ⟨hz, ht0, htT, hzlo⟩, rfl⟩, hr⟩
      refine ⟨z, ⟨hz, ⟨ht0, htT⟩, hzlo, ?_⟩, rfl⟩
      change (if z 1 ≤ -(1 / δ) then (-2 : ℝ) else if z 1 ≤ 0 then -1 else z 1) ≤ R at hr
      by_cases h1 : z 1 ≤ -(1 / δ)
      · exact (h1.trans hneg.le).trans hR
      · by_cases h2 : z 1 ≤ 0
        · exact h2.trans hR
        · simpa only [h1, h2, if_false] using hr
    · rintro ⟨z, ⟨hz, ⟨ht0, htT⟩, hzlo, hzR⟩, rfl⟩
      refine ⟨⟨z, ⟨hz, ht0, htT, hzlo⟩, rfl⟩, ?_⟩
      change (if z 1 ≤ -(1 / δ) then (-2 : ℝ) else if z 1 ≤ 0 then -1 else z 1) ≤ R
      by_cases h1 : z 1 ≤ -(1 / δ)
      · simp only [h1, if_true]; linarith
      · by_cases h2 : z 1 ≤ 0
        · simp only [h1, h2, if_false, if_true]; linarith
        · simpa only [h1, h2, if_false] using hzR
  have hinj : Set.InjOn (hammersleyCoupledCloudMark δ)
      (Z ∩ planarCoordinateSet (Ioc 0 T) (Ioc (-(1 / γ)) R)) := by
    intro x hx y hy hxy
    exact hcoord x hx.1 y hy.1 (congrArg Prod.fst hxy)
  have hlen : ({p | p ∈ L} : Set (ℝ × ℝ)).encard = (L.length : ℕ∞) := by
    have hfinite : ({p | p ∈ L} : Set (ℝ × ℝ)).Finite := L.toFinset.finite_toSet.subset (by simp)
    have hto : hfinite.toFinset = L.toFinset := by ext p; simp
    rw [hfinite.encard_eq_coe_toFinset_card, hto, List.toFinset_card_of_nodup hnodup]
  have henc : ({p | p ∈ L} : Set (ℝ × ℝ)).encard =
      (Z ∩ planarCoordinateSet (Ioc 0 T) (Ioc (-(1 / γ)) R)).encard := by
    rw [hset, hinj.encard_image]
  have hlen' := congrArg ENat.toNat (hlen.symm.trans henc)
  simpa only [ENat.toNat_coe, hammersleyCoupledCloudEvents, List.length_map, L, E] using hlen'

/-- The full event rectangle is the disjoint union of its update and sink
strips. -/
theorem hammersley_eventRectangle_eq_union (γ T R : ℝ) (hγ : 0 < γ) (hR : 0 ≤ R) :
    planarCoordinateSet (Ioc 0 T) (Ioc (-(1 / γ)) R) =
      planarCoordinateSet (Ioc 0 T) (Ioc 0 R) ∪ hammersleyAllSinkStrip γ T := by
  ext z
  simp only [planarCoordinateSet, hammersleyAllSinkStrip, Set.mem_setOf_eq,
    Set.mem_union, Set.mem_Ioc]
  constructor
  · rintro ⟨ht, hlo, hhi⟩
    by_cases h : 0 < z 1
    · exact Or.inl ⟨ht, h, hhi⟩
    · exact Or.inr ⟨ht, hlo, le_of_not_gt h⟩
  · rintro (⟨ht, hlo, hhi⟩ | ⟨ht, hlo, hhi⟩)
    · have hneg : -(1 / γ) < 0 := neg_lt_zero.mpr (one_div_pos.mpr hγ)
      exact ⟨ht, hneg.trans hlo, hhi⟩
    · exact ⟨ht, hlo, hhi.trans hR⟩

/-- On finite restrictions, the full event-rectangle count is the sum of
its update and sink counts. -/
theorem hammersley_eventRectangle_count (Z : Set Plane) (γ T R : ℝ) (hγ : 0 < γ) (hR : 0 ≤ R)
    (hU : (Z ∩ planarCoordinateSet (Ioc 0 T) (Ioc 0 R)).Finite)
    (hS : (Z ∩ hammersleyAllSinkStrip γ T).Finite) :
    (Z ∩ planarCoordinateSet (Ioc 0 T) (Ioc (-(1 / γ)) R)).encard.toNat =
      (Z ∩ planarCoordinateSet (Ioc 0 T) (Ioc 0 R)).encard.toNat +
        (Z ∩ hammersleyAllSinkStrip γ T).encard.toNat := by
  have hdisj : Disjoint (Z ∩ planarCoordinateSet (Ioc 0 T) (Ioc 0 R))
      (Z ∩ hammersleyAllSinkStrip γ T) := by
    apply Set.disjoint_left.mpr
    intro z hz1 hz2
    simp only [Set.mem_inter_iff, planarCoordinateSet, hammersleyAllSinkStrip,
      Set.mem_setOf_eq, Set.mem_Ioc] at hz1 hz2
    linarith [hz1.2.2.1, hz2.2.2.2]
  rw [hammersley_eventRectangle_eq_union γ T R hγ hR, Set.inter_union_distrib_left,
    Set.encard_union_eq hdisj, ENat.toNat_add (Set.encard_ne_top_iff.mpr hU)
      (Set.encard_ne_top_iff.mpr hS)]

/-- Over a time interval shorter than the source intensity, the number of
initial sources eventually exceeds the number of coupled events by any
fixed amount. -/
theorem IsPoissonPointProcess.ae_sources_dominate_coupledEvents
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : Ω → Set Plane}
    (hZ : IsPoissonPointProcess P Z volume) (T γ δ : ℝ)
    (hT : 0 ≤ T) (hγ : 0 < γ) (hTγ : T < γ) (hγδ : γ ≤ δ) :
    ∀ᵐ ω ∂P, ∀ K : ℕ, ∀ᶠ n : ℕ in atTop,
      ∀ (hE : HammersleyUpdatesLeftFinite (hammersleyCoupledPoissonEvents (Z ω) T γ δ))
        (hties : ∀ p ∈ hammersleyCoupledPoissonEvents (Z ω) T γ δ,
          ∀ q ∈ hammersleyCoupledPoissonEvents (Z ω) T γ δ, p.1 = q.1 → p = q),
      (hammersleyCoupledCloudEvents (hammersleyCoupledPoissonEvents (Z ω) T γ δ)
        hE hties ((n : ℝ) + 1)).length + K <
      (Z ω ∩ hammersleyBaseSourceStrip γ ((n : ℝ) + 1)).encard.toNat := by
  have hgap := hZ.ae_planarStrip_spatial_count_gap (-γ) 0 0 T (by linarith) hT (by linarith)
  have hties := prop31NoTiesStep_holds Ω P Z volume hZ (by
    intro K hK
    refine ⟨1, fun B hB hBK => ?_⟩
    simp)
  have hSink : ∀ᵐ ω ∂P, (Z ω ∩ hammersleyAllSinkStrip γ T).Finite := by
    apply hZ.ae_finite_inter
    · exact measurableSet_planarCoordinateSet measurableSet_Ioc measurableSet_Ioc
    · rw [hammersleyAllSinkStrip, volume_planarCoordinateSet_Ioc]
      finiteness
  have hUpdate (n : ℕ) : ∀ᵐ ω ∂P,
      (Z ω ∩ planarCoordinateSet (Ioc 0 T) (Ioc 0 ((n : ℝ) + 1))).Finite := by
    apply hZ.ae_finite_inter
    · exact measurableSet_planarCoordinateSet measurableSet_Ioc measurableSet_Ioc
    · rw [volume_planarCoordinateSet_Ioc]
      finiteness
  filter_upwards [hgap, hties, hSink, ae_all_iff.2 hUpdate] with ω hgapω hcoord hS hU
  have hcoord' : ∀ x ∈ Z ω, ∀ y ∈ Z ω, x 0 = y 0 → x = y :=
    fun x hx y hy he => hcoord x hx y hy (Or.inl he)
  intro K
  filter_upwards [hgapω ((Z ω ∩ hammersleyAllSinkStrip γ T).encard.toNat + K)] with n hn
  intro hE ht
  rw [hammersleyCoupledCloudEvents_length (Z ω) T γ δ _ hγ hγδ (by positivity) hcoord' hE ht,
    hammersley_eventRectangle_count (Z ω) γ T _ hγ (by positivity) (hU n) hS]
  change _ < (Z ω ∩ planarCoordinateSet (Ioc (-γ) 0) (Ioc 0 ((n : ℝ) + 1))).encard.toNat
  omega

end ParetoPeeling
