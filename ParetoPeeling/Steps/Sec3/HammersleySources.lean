import ParetoPeeling.Steps.Sec3.HammersleyBoundary

/-! # Boundary sources for particle evolutions

Inserting boundary particles can only increase the particle count, and each
insertion increases the excess over the source-free evolution by at most one.
-/

namespace ParetoPeeling

/-- A particle event either updates the configuration or inserts a source. -/
inductive HammersleyEvent (α : Type)
  | update (x : α)
  | source (x : α)

/-- The position of a particle event. -/
def HammersleyEvent.point {α : Type} : HammersleyEvent α → α
  | .update x => x
  | .source x => x

/-- The configuration after applying one particle event. -/
noncomputable def HammersleyEvent.apply {α : Type} [LinearOrder α]
    (A : Finset α) : HammersleyEvent α → Finset α
  | .update x => hammersleyUpdate A x
  | .source x => insert x A

/-- The ordinary update points in a list of particle events. -/
def hammersleyEventUpdates {α : Type} : List (HammersleyEvent α) → List α
  | [] => []
  | .update x :: xs => x :: hammersleyEventUpdates xs
  | .source _ :: xs => hammersleyEventUpdates xs

/-- The source positions in a list of particle events. -/
def hammersleyEventSources {α : Type} : List (HammersleyEvent α) → List α
  | [] => []
  | .update _ :: xs => hammersleyEventSources xs
  | .source x :: xs => x :: hammersleyEventSources xs

/-- The number of source insertions in a list of particle events. -/
def hammersleyEventSourceCount {α : Type} : List (HammersleyEvent α) → ℕ
  | [] => 0
  | .update _ :: xs => hammersleyEventSourceCount xs
  | .source _ :: xs => 1 + hammersleyEventSourceCount xs

/-- Evolve a configuration through ordinary updates and source insertions. -/
noncomputable def hammersleyEventEvolve {α : Type} [LinearOrder α]
    (A : Finset α) (events : List (HammersleyEvent α)) : Finset α :=
  events.foldl HammersleyEvent.apply A

/-- An event inserts only its own position and may remove old particles. -/
theorem HammersleyEvent.apply_subset_insert {α : Type} [LinearOrder α]
    (A : Finset α) (e : HammersleyEvent α) : e.apply A ⊆ insert e.point A := by
  cases e with
  | update x => exact hammersleyUpdate_subset_insert A x
  | source x => exact Finset.Subset.rfl

/-- Ordinary update points are fresh when they are applied. Source points may
be reused, including repeated insertions at the same boundary. -/
def HammersleyEventsFresh {α : Type} [LinearOrder α]
    (A : Finset α) : List (HammersleyEvent α) → Prop
  | [] => True
  | .update x :: xs => x ∉ A ∧ HammersleyEventsFresh (hammersleyUpdate A x) xs
  | .source x :: xs => HammersleyEventsFresh (insert x A) xs

/-- Distinct ordinary update points disjoint from the initial particles and
all source positions remain fresh throughout the evolution. -/
theorem hammersleyEventsFresh_of_nodup {α : Type} [LinearOrder α]
    (A : Finset α) (events : List (HammersleyEvent α))
    (hnd : (hammersleyEventUpdates events).Nodup)
    (hinit : ∀ x ∈ hammersleyEventUpdates events, x ∉ A)
    (hdisj : ∀ x ∈ hammersleyEventUpdates events,
      ∀ y ∈ hammersleyEventSources events, x ≠ y) :
    HammersleyEventsFresh A events := by
  classical
  induction events generalizing A with
  | nil => trivial
  | cons e es ih =>
    cases e with
    | update x =>
      have hnd' : (x :: hammersleyEventUpdates es).Nodup := hnd
      have hx : x ∉ A := hinit x (by simp [hammersleyEventUpdates])
      refine ⟨hx, ih (hammersleyUpdate A x) (List.nodup_cons.mp hnd').2 ?_ ?_⟩
      · intro y hy hyA
        have hm := hammersleyUpdate_subset_insert A x hyA
        rcases Finset.mem_insert.mp hm with hyx | hyA'
        · exact (List.nodup_cons.mp hnd').1 (hyx ▸ hy)
        · exact hinit y (by simp [hammersleyEventUpdates, hy]) hyA'
      · intro y hy z hz
        exact hdisj y (by simp [hammersleyEventUpdates, hy]) z
          (by simpa [hammersleyEventSources] using hz)
    | source x =>
      apply ih (insert x A) hnd
      · intro y hy hyA
        rcases Finset.mem_insert.mp hyA with hyx | hyA'
        · exact hdisj y hy x (by simp [hammersleyEventSources]) hyx
        · exact hinit y hy hyA'
      · intro y hy z hz
        exact hdisj y hy z (by simp [hammersleyEventSources, hz])

/-- A source-driven evolution dominates the source-free one. The excess
count is bounded by its initial excess plus the number of sources. -/
theorem hammersleyEventEvolve_card_comparison {α : Type} [LinearOrder α]
    (A B : Finset α) (hAB : A ⊆ B) (events : List (HammersleyEvent α))
    (hfresh : HammersleyEventsFresh B events) :
    hammersleyEvolve A (hammersleyEventUpdates events) ⊆ hammersleyEventEvolve B events ∧
      (hammersleyEventEvolve B events).card -
        (hammersleyEvolve A (hammersleyEventUpdates events)).card ≤
          B.card - A.card + hammersleyEventSourceCount events := by
  classical
  induction events generalizing A B with
  | nil =>
    simp only [hammersleyEvolve, hammersleyEventEvolve, hammersleyEventUpdates,
      hammersleyEventSourceCount, List.foldl_nil, Nat.add_zero]
    exact ⟨hAB, le_rfl⟩
  | cons e es ih =>
    cases e with
    | update x =>
      have he : x ∉ B := hfresh.1
      have hgap := hammersleyUpdate_card_gap_le hAB x he
      have h := ih (hammersleyUpdate A x) (hammersleyUpdate B x)
        (hammersleyUpdate_mono hAB x) hfresh.2
      simpa only [hammersleyEventUpdates, hammersleyEventSourceCount,
        hammersleyEventEvolve, List.foldl_cons, HammersleyEvent.apply,
        hammersleyEvolve] using ⟨h.1, h.2.trans (Nat.add_le_add_right hgap _)⟩
    | source x =>
      have hsub : A ⊆ insert x B := hAB.trans (Finset.subset_insert _ _)
      have h := ih A (insert x B) hsub hfresh
      have hcard : (insert x B).card ≤ B.card + 1 := Finset.card_insert_le _ _
      have hbase : A.card ≤ B.card := Finset.card_le_card hAB
      have hgap : (insert x B).card - A.card ≤ B.card - A.card + 1 := by omega
      refine ⟨?_, ?_⟩
      · simpa only [hammersleyEventUpdates, hammersleyEventEvolve, List.foldl_cons,
          HammersleyEvent.apply] using h.1
      · simpa only [hammersleyEventUpdates, hammersleyEventSourceCount,
          hammersleyEventEvolve, List.foldl_cons, HammersleyEvent.apply] using
          (show (hammersleyEventEvolve (insert x B) es).card -
            (hammersleyEvolve A (hammersleyEventUpdates es)).card ≤
              B.card - A.card + (1 + hammersleyEventSourceCount es) by omega)

end ParetoPeeling
