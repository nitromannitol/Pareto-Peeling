import ParetoPeeling.Steps.Sec3.HammersleyNoSourceOrder

/-! # Stationary particles below an isolated particle

Below a surviving isolated particle, omitting sources and sinks cannot remove
any stationary particle.
-/

namespace ParetoPeeling

/-- Below a surviving isolated particle, the stationary configuration is
contained in the source-free, sink-free evolution driven by the same updates. -/
theorem hammersleyStationary_subset_empty_below_isolated {α : Type} [LinearOrder α]
    (B : Finset α) (events : List (HammersleySinkEvent α)) (c c' r : α)
    (hc : c ∉ B) (hpos : ∀ y ∈ B, c ≤ y)
    (hf : HammersleySinkEventsFresh (insert c B) events)
    (hc' : c' ∉ hammersleySinkEvolve B events)
    (heq : hammersleySinkEvolve (insert c B) events = insert c' (hammersleySinkEvolve B events))
    (hr : r < c') :
    (hammersleySinkEvolve B events).filter (fun y => y ≤ r) ⊆
      (hammersleyEvolve ∅ (hammersleySinkUpdates events)).filter (fun y => y ≤ r) := by
  classical
  have horder : ∀ y ∈ B \ (∅ : Finset α), c ≤ y := by
    intro y hy
    exact hpos y (Finset.mem_sdiff.mp hy).1
  have hno := hammersleySinkEvolve_noSource_order events ∅ B (Finset.empty_subset B)
    c c' hc horder hf hc' heq
  intro y hy
  obtain ⟨hyB, hyr⟩ := Finset.mem_filter.mp hy
  have hyA : y ∈ hammersleySinkEvolve ∅ events := by
    by_contra hn
    have hcy := hno y (Finset.mem_sdiff.mpr ⟨hyB, hn⟩)
    exact (not_le_of_gt (hyr.trans_lt hr)) hcy
  have hyE := hammersleySinkEvolve_subset_evolve ∅ events hyA
  exact Finset.mem_filter.mpr ⟨hyE, hyr⟩

end ParetoPeeling
