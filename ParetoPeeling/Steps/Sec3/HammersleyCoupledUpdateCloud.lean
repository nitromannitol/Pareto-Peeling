import ParetoPeeling.Steps.Sec3.HammersleyStationaryBelowIsolated
import ParetoPeeling.Steps.Sec3.HammersleyClosedBoxUpperMean

/-! # Coupled updates and the planar Poisson cloud

The ordinary updates in a coupled source-and-sink cloud are exactly the
updates of the original planar cloud when its axes contain no points.
-/

open Set MeasureTheory ProbabilityTheory Filter Topology
namespace ParetoPeeling

/-- Ordinary coupled updates agree with the planar cloud's chronologically
ordered updates when no cloud point lies on either coordinate axis. -/
theorem hammersleyCoupledUpdates_eq_planarUpdates
    (Z : Set Plane) (T γ δ R : ℝ) (hγ : 0 < γ) (hδ : 0 < δ)
    (haxes : ∀ z ∈ Z, z 0 ≠ 0 ∧ z 1 ≠ 0)
    (hE : HammersleyUpdatesLeftFinite (hammersleyCoupledPoissonEvents Z T γ δ))
    (htE : ∀ p ∈ hammersleyCoupledPoissonEvents Z T γ δ,
      ∀ q ∈ hammersleyCoupledPoissonEvents Z T γ δ, p.1 = q.1 → p = q)
    (hU : HammersleyUpdatesLeftFinite (hammersleyPoissonUpdates Z T))
    (htU : ∀ p ∈ hammersleyPoissonUpdates Z T,
      ∀ q ∈ hammersleyPoissonUpdates Z T, p.1 = q.1 → p = q) :
    hammersleySinkUpdates ((hammersleyCoupledCloudEvents
      (hammersleyCoupledPoissonEvents Z T γ δ) hE htE R).map HammersleyCoupledEvent.lower) =
      (hammersleyOrderedUpdates (hammersleyPoissonUpdates Z T) hU htU R).map Prod.snd := by
  classical
  let E := hammersleyCoupledPoissonEvents Z T γ δ
  let U := hammersleyPoissonUpdates Z T
  let L := hammersleyOrderedUpdates E hE htE R
  let L' := L.filter (fun p => decide (p.2 ≠ -2 ∧ p.2 ≠ -1))
  have hlist : L' = hammersleyOrderedUpdates U hU htU R := by
    let rel (p q : ℝ × ℝ) : Prop := p.1 < q.1
    letI : Std.Irrefl rel := ⟨fun p => lt_irrefl p.1⟩
    apply List.Pairwise.eq_of_mem_iff (r := rel)
    · exact (pairwise_hammersleyOrderedUpdates E hE htE R).sublist List.filter_sublist
    · exact pairwise_hammersleyOrderedUpdates U hU htU R
    · intro p
      simp only [L', L, List.mem_filter, decide_eq_true_eq, mem_hammersleyOrderedUpdates]
      constructor
      · rintro ⟨⟨hp, hpR⟩, hp2, hp1⟩
        obtain ⟨z, ⟨hz, ht0, htT, _⟩, rfl⟩ := hp
        have hzmark := hammersleyCoupledCloudMark_update δ hδ z hp2 hp1
        have he : hammersleyCoupledCloudMark δ z = planarOrderEmbedding z := by
          apply Prod.ext
          · rfl
          · exact hzmark.2
        rw [he] at hpR ⊢
        exact ⟨⟨z, ⟨hz, ht0.le, htT, hzmark.1.le⟩, rfl⟩, hpR⟩
      · rintro ⟨hp, hpR⟩
        obtain ⟨z, ⟨hz, ht0, htT, hz0⟩, rfl⟩ := hp
        have hax := haxes z hz
        have htpos : 0 < z 0 := lt_of_le_of_ne ht0 (Ne.symm hax.1)
        have hzpos : 0 < z 1 := lt_of_le_of_ne hz0 (Ne.symm hax.2)
        have hlo : -(1 / γ) < z 1 := (neg_lt_zero.mpr (one_div_pos.mpr hγ)).trans hzpos
        have he : hammersleyCoupledCloudMark δ z = planarOrderEmbedding z := by
          apply Prod.ext
          · rfl
          · change (if z 1 ≤ -(1 / δ) then (-2 : ℝ) else if z 1 ≤ 0 then -1 else z 1) = z 1
            rw [if_neg (not_le.mpr ((neg_lt_zero.mpr (one_div_pos.mpr hδ)).trans hzpos)),
              if_neg (not_le.mpr hzpos)]
        have hpE : planarOrderEmbedding z ∈ E := by
          exact ⟨z, ⟨hz, htpos, htT, hlo⟩, he⟩
        refine ⟨⟨hpE, hpR⟩, ?_, ?_⟩
        · change z 1 ≠ -2
          linarith
        · change z 1 ≠ -1
          linarith
  change hammersleySinkUpdates ((L.map (fun p => hammersleyCoupledEventOfMark p.2)).map
    HammersleyCoupledEvent.lower) = _
  rw [hammersleyCoupledEvents_updates_eq, hammersleyCoupledUpper_updates]
  change L'.map Prod.snd = _
  rw [hlist]

/-- In the common cloud, stationary particles below the isolated particle
are particles of the source-free Poisson evolution. -/
theorem HammersleyIsolatedWitness.stationary_subset_empty_below
    {Z : Set Plane} {T γ δ c : ℝ} (hγ : 0 < γ) (hγδ : γ ≤ δ)
    (hspace : ∀ x ∈ Z, ∀ y ∈ Z, x 1 = y 1 → x = y)
    (haxes : ∀ z ∈ Z, z 0 ≠ 0 ∧ z 1 ≠ 0)
    (hB : HammersleyLeftFinite (hammersleyPoissonSources Z δ))
    (hU : HammersleyUpdatesLeftFinite (hammersleyPoissonUpdates Z T))
    (htU : ∀ p ∈ hammersleyPoissonUpdates Z T,
      ∀ q ∈ hammersleyPoissonUpdates Z T, p.1 = q.1 → p = q)
    (hc : HammersleyIsolatedWitness Z T γ δ c) (r : ℝ) (hr : 0 ≤ r) (hrc : r < c) :
    ∀ (hA : HammersleyLeftFinite (hammersleyPoissonSources Z γ))
      (hE : HammersleyUpdatesLeftFinite (hammersleyCoupledPoissonEvents Z T γ δ))
      (ht : ∀ p ∈ hammersleyCoupledPoissonEvents Z T γ δ,
        ∀ q ∈ hammersleyCoupledPoissonEvents Z T γ δ, p.1 = q.1 → p = q),
      hammersleyCoupledCloudLower (hammersleyPoissonSources Z γ) hA
        (hammersleyCoupledPoissonEvents Z T γ δ) hE ht r ⊆
        hammersleyCloudTruncated ∅ hammersleyLeftFinite_empty (hammersleyPoissonUpdates Z T) hU htU r := by
  classical
  intro hA hE ht
  obtain ⟨hA', hE', ht', S, hS, hcnot, hceq⟩ := hc
  let M := max r S
  have hrM : r ≤ M := le_max_left _ _
  have hSM : S ≤ M := le_max_right _ _
  have hM : 0 ≤ M := hr.trans hrM
  have hδ : 0 < δ := hγ.trans_le hγδ
  let A := hammersleyPoissonSources Z γ
  let E := hammersleyCoupledPoissonEvents Z T γ δ
  let U := hammersleyPoissonUpdates Z T
  let B := (hA M).toFinset
  let events := (hammersleyCoupledCloudEvents E hE ht M).map HammersleyCoupledEvent.lower
  have hf : HammersleySinkEventsFresh (insert 0 B) events :=
    hammersleyCoupledLower_origin_fresh Z T γ δ M hγδ hδ hspace hA hB hE ht
  have hstable := hammersleyCoupledCloudLower_isolated_consistent A hA E hE ht
    S M c hS hSM hf hcnot hceq
  have hcM : c ∉ hammersleySinkEvolve B events := hstable.1
  have hceqM : hammersleySinkEvolve (insert 0 B) events =
      insert c (hammersleySinkEvolve B events) := by
    simpa only [hammersleyCoupledCloudLower, HammersleyLeftFinite.insert_toFinset hA 0 M hM,
      B, events, A, E] using hstable.2
  have hpos (x : ℝ) (hx : x ∈ B) : 0 ≤ x := by
    have hx' : x ∈ A ∩ Iic M := by simpa [B] using hx
    exact (hammersleyPoissonSources_subset_Ioi Z γ hx'.1).le
  have hzero : (0 : ℝ) ∉ B := by
    intro hx
    have hx' : (0 : ℝ) ∈ A ∩ Iic M := by simpa [B] using hx
    exact (lt_irrefl (0 : ℝ)) (hammersleyPoissonSources_subset_Ioi Z γ hx'.1)
  have hsub := hammersleyStationary_subset_empty_below_isolated B events 0 c r
    hzero hpos hf hcM hceqM hrc
  have hupdates := hammersleyCoupledUpdates_eq_planarUpdates Z T γ δ M hγ hδ haxes hE ht hU htU
  have hchain : hammersleyEvolve ∅ (hammersleySinkUpdates events) =
      hammersleyCloudTruncated ∅ hammersleyLeftFinite_empty U hU htU M := by
    rw [show hammersleySinkUpdates events = (hammersleyOrderedUpdates U hU htU M).map Prod.snd from hupdates]
    simp only [hammersleyCloudTruncated]
    congr 1
    simp
  rw [hchain, hammersleyCloudTruncated_filter ∅ hammersleyLeftFinite_empty U hU htU hrM] at hsub
  have hleft : (hammersleySinkEvolve B events).filter (fun y => y ≤ r) =
      hammersleyCoupledCloudLower A hA E hE ht r := by
    exact hammersleyCoupledCloudLower_filter A hA E hE ht hr hrM
  rwa [hleft] at hsub

end ParetoPeeling
