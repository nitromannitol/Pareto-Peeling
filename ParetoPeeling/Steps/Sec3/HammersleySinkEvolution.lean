import ParetoPeeling.Steps.Sec3.HammersleySink
import ParetoPeeling.Steps.Sec3.HammersleyFlux

/-! # Hammersley evolution with a boundary sink

Updates and sink events evolve finite configurations in chronological order.
Coupling with the sink-free evolution preserves particle inclusion.
-/

namespace ParetoPeeling

/-- An ordinary update or a removal at the left boundary. -/
inductive HammersleySinkEvent (α : Type)
  | update (x : α)
  | sink

/-- Apply an update or a sink to a particle configuration. -/
noncomputable def HammersleySinkEvent.apply {α : Type} [LinearOrder α]
    (A : Finset α) : HammersleySinkEvent α → Finset α
  | .update x => hammersleyUpdate A x
  | .sink => hammersleySink A

/-- Ordinary update locations from a list of sink events. -/
def hammersleySinkUpdates {α : Type} : List (HammersleySinkEvent α) → List α
  | [] => []
  | .update x :: es => x :: hammersleySinkUpdates es
  | .sink :: es => hammersleySinkUpdates es

/-- Evolve through updates and sink events. -/
noncomputable def hammersleySinkEvolve {α : Type} [LinearOrder α]
    (A : Finset α) (events : List (HammersleySinkEvent α)) : Finset α :=
  events.foldl HammersleySinkEvent.apply A

/-- Coupled evolutions with the same updates and sinks preserve inclusion. -/
theorem hammersleySinkEvolve_mono {α : Type} [LinearOrder α]
    {A B : Finset α} (hAB : A ⊆ B) (events : List (HammersleySinkEvent α)) :
    hammersleySinkEvolve A events ⊆ hammersleySinkEvolve B events := by
  induction events generalizing A B with
  | nil => exact hAB
  | cons e es ih =>
    cases e with
    | update x => exact ih (hammersleyUpdate_mono hAB x)
    | sink => exact ih (hammersleySink_mono hAB)

/-- Removing particles at the sink cannot increase the final configuration. -/
theorem hammersleySinkEvolve_subset_evolve {α : Type} [LinearOrder α]
    (A : Finset α) (events : List (HammersleySinkEvent α)) :
    hammersleySinkEvolve A events ⊆ hammersleyEvolve A (hammersleySinkUpdates events) := by
  induction events generalizing A with
  | nil => exact Finset.Subset.rfl
  | cons e es ih =>
    cases e with
    | update x => exact ih (hammersleyUpdate A x)
    | sink =>
      exact (ih (hammersleySink A)).trans
        (hammersleyEvolve_mono (hammersleySink_subset A) (hammersleySinkUpdates es))

/-- The number of sink events in a chronological list. -/
def hammersleySinkCount {α : Type} : List (HammersleySinkEvent α) → ℕ
  | [] => 0
  | .update _ :: es => hammersleySinkCount es
  | .sink :: es => 1 + hammersleySinkCount es

/-- In a shared evolution, sink events can increase the particle-count gap
by at most one each. -/
theorem hammersleySinkEvolve_card_comparison {α : Type} [LinearOrder α]
    (A B : Finset α) (hAB : A ⊆ B) (events : List (HammersleySinkEvent α))
    (hnd : (hammersleySinkUpdates events).Nodup)
    (hfresh : ∀ x ∈ hammersleySinkUpdates events, x ∉ B) :
    hammersleySinkEvolve A events ⊆ hammersleyEvolve B (hammersleySinkUpdates events) ∧
      (hammersleyEvolve B (hammersleySinkUpdates events)).card -
          (hammersleySinkEvolve A events).card ≤
        B.card - A.card + hammersleySinkCount events := by
  classical
  induction events generalizing A B with
  | nil =>
    simp only [hammersleySinkEvolve, hammersleyEvolve, hammersleySinkUpdates,
      hammersleySinkCount, List.foldl_nil, Nat.add_zero]
    exact ⟨hAB, le_rfl⟩
  | cons e es ih =>
    cases e with
    | update x =>
      have hnd' : (x :: hammersleySinkUpdates es).Nodup := hnd
      have hx : x ∉ B := hfresh x (by simp [hammersleySinkUpdates])
      have hfresh' : ∀ y ∈ hammersleySinkUpdates es, y ∉ hammersleyUpdate B x := by
        intro y hy hyB
        rcases Finset.mem_insert.mp (hammersleyUpdate_subset_insert B x hyB) with hyx | hyB'
        · exact (List.nodup_cons.mp hnd').1 (hyx ▸ hy)
        · exact hfresh y (by simp [hammersleySinkUpdates, hy]) hyB'
      have hgap := hammersleyUpdate_card_gap_le hAB x hx
      have h := ih (hammersleyUpdate A x) (hammersleyUpdate B x)
        (hammersleyUpdate_mono hAB x) (List.nodup_cons.mp hnd').2 hfresh'
      simpa only [hammersleySinkUpdates, hammersleySinkCount, hammersleySinkEvolve,
        hammersleyEvolve, List.foldl_cons, HammersleySinkEvent.apply] using
        ⟨h.1, h.2.trans (Nat.add_le_add_right hgap _)⟩
    | sink =>
      have hsub : hammersleySink A ⊆ B := (hammersleySink_subset A).trans hAB
      have h := ih (hammersleySink A) B hsub hnd hfresh
      have hsink := card_hammersleySink_add A
      have hcard := Finset.card_le_card hAB
      have hgap : B.card - (hammersleySink A).card ≤ B.card - A.card + 1 := by
        split_ifs at hsink <;> omega
      refine ⟨?_, ?_⟩
      · simpa only [hammersleySinkUpdates, hammersleySinkEvolve, List.foldl_cons,
          HammersleySinkEvent.apply] using h.1
      · simpa only [hammersleySinkUpdates, hammersleySinkCount, hammersleySinkEvolve,
          List.foldl_cons, HammersleySinkEvent.apply] using
          (show (hammersleyEvolve B (hammersleySinkUpdates es)).card -
            (hammersleySinkEvolve (hammersleySink A) es).card ≤
              B.card - A.card + (1 + hammersleySinkCount es) by omega)

/-- The empty-start sink-free count is at most the sink-driven count plus
the total number of sink events. -/
theorem hammersleyEvolve_empty_card_le_sink_add_count {α : Type} [LinearOrder α]
    (A : Finset α) (events : List (HammersleySinkEvent α))
    (hnd : (hammersleySinkUpdates events).Nodup)
    (hfresh : ∀ x ∈ hammersleySinkUpdates events, x ∉ A) :
    (hammersleyEvolve ∅ (hammersleySinkUpdates events)).card ≤
      (hammersleySinkEvolve A events).card + hammersleySinkCount events := by
  have h := hammersleySinkEvolve_card_comparison A A (Finset.Subset.rfl) events hnd hfresh
  have hmono := Finset.card_le_card
    (hammersleyEvolve_mono (Finset.empty_subset A) (hammersleySinkUpdates events))
  simp only [Nat.sub_self, Nat.zero_add] at h
  omega

/-- Every ordinary update is fresh when it is applied. -/
def HammersleySinkEventsFresh {α : Type} [LinearOrder α]
    (A : Finset α) : List (HammersleySinkEvent α) → Prop
  | [] => True
  | .update x :: es => x ∉ A ∧ HammersleySinkEventsFresh (hammersleyUpdate A x) es
  | .sink :: es => HammersleySinkEventsFresh (hammersleySink A) es

/-- Distinct updates disjoint from the initial particles remain fresh even
when sink events are interspersed. -/
theorem hammersleySinkEventsFresh_of_nodup {α : Type} [LinearOrder α]
    (A : Finset α) (events : List (HammersleySinkEvent α))
    (hnd : (hammersleySinkUpdates events).Nodup)
    (hinit : ∀ x ∈ hammersleySinkUpdates events, x ∉ A) :
    HammersleySinkEventsFresh A events := by
  classical
  induction events generalizing A with
  | nil => trivial
  | cons e es ih =>
    cases e with
    | update x =>
      have hnd' : (x :: hammersleySinkUpdates es).Nodup := hnd
      have hx : x ∉ A := hinit x (by simp [hammersleySinkUpdates])
      refine ⟨hx, ih (hammersleyUpdate A x) (List.nodup_cons.mp hnd').2 ?_⟩
      intro y hy hyA
      rcases Finset.mem_insert.mp (hammersleyUpdate_subset_insert A x hyA) with hyx | hyA'
      · exact (List.nodup_cons.mp hnd').1 (hyx ▸ hy)
      · exact hinit y (by simp [hammersleySinkUpdates, hy]) hyA'
    | sink =>
      apply ih (hammersleySink A) hnd
      intro x hx hxA
      exact hinit x hx (hammersleySink_subset A hxA)

/-- The number of ordinary update arrivals below the cutoff, counted using
the configuration before each update. -/
noncomputable def hammersleySinkEventFlux {α : Type} [LinearOrder α]
    (A : Finset α) (events : List (HammersleySinkEvent α)) (r : α) : ℕ := by
  classical
  exact match events with
  | [] => 0
  | .update x :: es =>
      (if x ≤ r ∧ ¬ ∃ y ∈ A, x < y ∧ y ≤ r then 1 else 0) +
        hammersleySinkEventFlux (hammersleyUpdate A x) es r
  | .sink :: es => hammersleySinkEventFlux (hammersleySink A) es r

/-- The number of sink events that remove a particle below the cutoff. -/
noncomputable def hammersleySinkLoss {α : Type} [LinearOrder α]
    (A : Finset α) (events : List (HammersleySinkEvent α)) (r : α) : ℕ := by
  classical
  exact match events with
  | [] => 0
  | .update x :: es => hammersleySinkLoss (hammersleyUpdate A x) es r
  | .sink :: es => (if ∃ y ∈ A, y ≤ r then 1 else 0) +
      hammersleySinkLoss (hammersleySink A) es r

/-- The final count and sink losses equal the initial count and update
arrivals at or below a cutoff. -/
theorem card_hammersleySinkEvolve_filter_le_add_loss {α : Type} [LinearOrder α]
    (A : Finset α) (events : List (HammersleySinkEvent α)) (r : α)
    (hfresh : HammersleySinkEventsFresh A events) :
    ((hammersleySinkEvolve A events).filter (fun y => y ≤ r)).card +
        hammersleySinkLoss A events r =
      (A.filter (fun y => y ≤ r)).card + hammersleySinkEventFlux A events r := by
  classical
  induction events generalizing A with
  | nil => simp [hammersleySinkEvolve, hammersleySinkLoss, hammersleySinkEventFlux]
  | cons e es ih =>
    cases e with
    | update x =>
      have h := ih (hammersleyUpdate A x) hfresh.2
      have hstep := card_hammersleyUpdate_filter_le_eq A x r hfresh.1
      simp only [hammersleySinkEvolve, List.foldl_cons, HammersleySinkEvent.apply,
        hammersleySinkLoss, hammersleySinkEventFlux] at h ⊢
      omega
    | sink =>
      have h := ih (hammersleySink A) hfresh
      have hstep := card_hammersleySink_filter_le_add A r
      simp only [hammersleySinkEvolve, List.foldl_cons, HammersleySinkEvent.apply,
        hammersleySinkLoss, hammersleySinkEventFlux] at h ⊢
      omega

/-- Particle conservation in an interval for updates and sink events. -/
theorem card_hammersleySinkEvolve_interval_add_flux {α : Type} [LinearOrder α]
    (A : Finset α) (events : List (HammersleySinkEvent α)) (l r : α) (hlr : l ≤ r)
    (hfresh : HammersleySinkEventsFresh A events) :
    ((hammersleySinkEvolve A events).filter (fun y => l < y ∧ y ≤ r)).card +
        hammersleySinkLoss A events r + hammersleySinkEventFlux A events l =
      (A.filter (fun y => l < y ∧ y ≤ r)).card +
        hammersleySinkLoss A events l + hammersleySinkEventFlux A events r := by
  classical
  have hsplit (B : Finset α) :
      (B.filter (fun y => y ≤ r)).card =
        (B.filter (fun y => y ≤ l)).card +
          (B.filter (fun y => l < y ∧ y ≤ r)).card := by
    have h := Finset.card_filter_add_card_filter_not (s := B.filter (fun y => y ≤ r))
      (fun y => y ≤ l)
    have hleft : (B.filter (fun y => y ≤ r)).filter (fun y => y ≤ l) =
        B.filter (fun y => y ≤ l) := by
      ext y
      simp only [Finset.mem_filter]
      exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.trans hlr⟩, h.2⟩⟩
    have hright : (B.filter (fun y => y ≤ r)).filter (fun y => ¬ y ≤ l) =
        B.filter (fun y => l < y ∧ y ≤ r) := by
      ext y
      simp only [Finset.mem_filter, not_le]
      tauto
    rw [hleft, hright] at h
    exact h.symm
  have hl := card_hammersleySinkEvolve_filter_le_add_loss A events l hfresh
  have hr := card_hammersleySinkEvolve_filter_le_add_loss A events r hfresh
  rw [hsplit (hammersleySinkEvolve A events), hsplit A] at hr
  omega

end ParetoPeeling
