import Mathlib.Data.Finset.Max

/-! # Finite Hammersley updates

A point moves the nearest particle strictly to its right to its own location,
or creates a particle if none lies to its right.
-/

namespace ParetoPeeling

/-- The finite Hammersley particle update at `x`. -/
noncomputable def hammersleyUpdate {α : Type} [LinearOrder α] (A : Finset α) (x : α) : Finset α := by
  classical
  let R := A.filter (fun y => x < y)
  exact if h : R.Nonempty then insert x (A.erase (R.min' h)) else insert x A

/-- Every update places a particle at the update point. -/
theorem mem_hammersleyUpdate {α : Type} [LinearOrder α] (A : Finset α) (x : α) :
    x ∈ hammersleyUpdate A x := by
  classical
  dsimp only [hammersleyUpdate]
  split <;> simp

/-- An update only removes particles or inserts the update point. -/
theorem hammersleyUpdate_subset_insert {α : Type} [LinearOrder α] (A : Finset α) (x : α) :
    hammersleyUpdate A x ⊆ insert x A := by
  classical
  dsimp only [hammersleyUpdate]
  split
  · exact Finset.insert_subset_insert _ (Finset.erase_subset _ _)
  · exact fun _ h => h

/-- Coupling two finite particle systems with the same updates preserves set
inclusion of their configurations. -/
theorem hammersleyUpdate_mono {α : Type} [LinearOrder α]
    {A B : Finset α} (hAB : A ⊆ B) (x : α) :
    hammersleyUpdate A x ⊆ hammersleyUpdate B x := by
  classical
  let RA := A.filter (fun y => x < y)
  let RB := B.filter (fun y => x < y)
  have hR : RA ⊆ RB := Finset.filter_subset_filter _ hAB
  by_cases hA : RA.Nonempty
  · have hB : RB.Nonempty := hA.mono hR
    intro a ha
    change a ∈ (if h : RA.Nonempty then insert x (A.erase (RA.min' h)) else insert x A) at ha
    change a ∈ (if h : RB.Nonempty then insert x (B.erase (RB.min' h)) else insert x B)
    simp only [dif_pos hA, Finset.mem_insert, Finset.mem_erase] at ha
    simp only [dif_pos hB, Finset.mem_insert, Finset.mem_erase]
    rcases ha with rfl | ⟨haAmin, haA⟩
    · exact Or.inl rfl
    · right
      refine ⟨?_, hAB haA⟩
      intro haBmin
      have haAbove : x < a := by
        rw [haBmin]
        exact (Finset.mem_filter.mp (Finset.min'_mem RB hB)).2
      have haRA : a ∈ RA := Finset.mem_filter.mpr ⟨haA, haAbove⟩
      have hminA : RA.min' hA ≤ a := Finset.min'_le RA a haRA
      have hminB : RB.min' hB ≤ RA.min' hA :=
        Finset.min'_le RB _ (hR (Finset.min'_mem RA hA))
      have heq : a = RA.min' hA := le_antisymm (haBmin ▸ hminB) hminA
      exact haAmin heq
  · by_cases hB : RB.Nonempty
    · intro a ha
      change a ∈ (if h : RA.Nonempty then insert x (A.erase (RA.min' h)) else insert x A) at ha
      change a ∈ (if h : RB.Nonempty then insert x (B.erase (RB.min' h)) else insert x B)
      simp only [dif_neg hA, Finset.mem_insert] at ha
      simp only [dif_pos hB, Finset.mem_insert, Finset.mem_erase]
      rcases ha with rfl | haA
      · exact Or.inl rfl
      · right
        refine ⟨?_, hAB haA⟩
        intro haBmin
        have haAbove : x < a := by
          rw [haBmin]
          exact (Finset.mem_filter.mp (Finset.min'_mem RB hB)).2
        exact hA ⟨a, Finset.mem_filter.mpr ⟨haA, haAbove⟩⟩
    · intro a ha
      change a ∈ (if h : RA.Nonempty then insert x (A.erase (RA.min' h)) else insert x A) at ha
      change a ∈ (if h : RB.Nonempty then insert x (B.erase (RB.min' h)) else insert x B)
      simp only [dif_neg hA, dif_neg hB, Finset.mem_insert] at ha ⊢
      exact ha.elim Or.inl (fun haA => Or.inr (hAB haA))

/-- If the inserted particle is the first one to the right of an update,
that update replaces it and leaves the other particles unchanged. -/
theorem hammersleyUpdate_insert_first {α : Type} [LinearOrder α]
    (A : Finset α) (x a : α) (ha : a ∉ A) (hxa : x < a)
    (hfirst : ∀ b ∈ A, x < b → a ≤ b) :
    hammersleyUpdate (insert a A) x = insert x A := by
  classical
  let R := (insert a A).filter (fun y => x < y)
  have haR : a ∈ R := by simp [R, hxa]
  have hR : R.Nonempty := ⟨a, haR⟩
  have hmin : R.min' hR = a := by
    apply le_antisymm (Finset.min'_le R a haR)
    apply Finset.le_min' R
    intro b hb
    obtain ⟨hbA, hxb⟩ := Finset.mem_filter.mp hb
    rcases Finset.mem_insert.mp hbA with rfl | hbA
    · exact le_rfl
    · exact hfirst b hbA hxb
  change (if h : R.Nonempty then insert x ((insert a A).erase (R.min' h))
    else insert x (insert a A)) = insert x A
  rw [dif_pos hR, hmin]
  simp [ha]

/-- A shared update matches two configurations differing by one particle
when each differing particle is the first to the right of the update. -/
theorem hammersleyUpdate_match_insertions {α : Type} [LinearOrder α]
    (A : Finset α) (x a b : α) (ha : a ∉ A) (hb : b ∉ A)
    (hxa : x < a) (hxb : x < b)
    (hfirsta : ∀ z ∈ A, x < z → a ≤ z)
    (hfirstb : ∀ z ∈ A, x < z → b ≤ z) :
    hammersleyUpdate (insert a A) x = hammersleyUpdate (insert b A) x := by
  rw [hammersleyUpdate_insert_first A x a ha hxa hfirsta,
    hammersleyUpdate_insert_first A x b hb hxb hfirstb]


/-- If the update point is new and there is a particle to its right, the
update preserves the number of particles. -/
theorem card_hammersleyUpdate_of_exists_right {α : Type} [LinearOrder α]
    (A : Finset α) (x : α) (hx : x ∉ A) (h : ∃ y ∈ A, x < y) :
    (hammersleyUpdate A x).card = A.card := by
  classical
  let R := A.filter (fun y => x < y)
  have hR : R.Nonempty := by
    obtain ⟨y, hy, hxy⟩ := h
    exact ⟨y, Finset.mem_filter.mpr ⟨hy, hxy⟩⟩
  have hmin : R.min' hR ∈ A := (Finset.mem_filter.mp (Finset.min'_mem R hR)).1
  have hx' : x ∉ A.erase (R.min' hR) := fun hmem => hx (Finset.mem_of_mem_erase hmem)
  change (if h : R.Nonempty then insert x (A.erase (R.min' h)) else insert x A).card = A.card
  have hcard : 0 < A.card := Finset.card_pos.mpr ⟨_, hmin⟩
  rw [dif_pos hR, Finset.card_insert_of_notMem hx', Finset.card_erase_of_mem hmin]
  omega

/-- If there is no particle to the right, an update at a new point creates
one additional particle. -/
theorem card_hammersleyUpdate_of_no_right {α : Type} [LinearOrder α]
    (A : Finset α) (x : α) (hx : x ∉ A) (h : ∀ y ∈ A, y ≤ x) :
    (hammersleyUpdate A x).card = A.card + 1 := by
  classical
  let R := A.filter (fun y => x < y)
  have hR : ¬ R.Nonempty := by
    rintro ⟨y, hy⟩
    have hy' := Finset.mem_filter.mp hy
    exact (not_lt_of_ge (h y hy'.1)) hy'.2
  change (if h : R.Nonempty then insert x (A.erase (R.min' h)) else insert x A).card = A.card + 1
  rw [dif_neg hR, Finset.card_insert_of_notMem hx]


/-- For coupled configurations and an update point absent from the larger
configuration, the excess number of particles cannot increase. -/
theorem hammersleyUpdate_card_gap_le {α : Type} [LinearOrder α]
    {A B : Finset α} (hAB : A ⊆ B) (x : α) (hx : x ∉ B) :
    (hammersleyUpdate B x).card - (hammersleyUpdate A x).card ≤ B.card - A.card := by
  classical
  have hxA : x ∉ A := fun h => hx (hAB h)
  have hcard : A.card ≤ B.card := Finset.card_le_card hAB
  by_cases hA : ∃ y ∈ A, x < y
  · obtain ⟨y, hy, hxy⟩ := hA
    have hB : ∃ y ∈ B, x < y := ⟨y, hAB hy, hxy⟩
    rw [card_hammersleyUpdate_of_exists_right A x hxA ⟨y, hy, hxy⟩,
      card_hammersleyUpdate_of_exists_right B x hx hB]
  · have hA' : ∀ y ∈ A, y ≤ x := by
      intro y hy
      exact le_of_not_gt (fun hyx => hA ⟨y, hy, hyx⟩)
    by_cases hB : ∃ y ∈ B, x < y
    · rw [card_hammersleyUpdate_of_no_right A x hxA hA',
        card_hammersleyUpdate_of_exists_right B x hx hB]
      omega
    · have hB' : ∀ y ∈ B, y ≤ x := by
        intro y hy
        exact le_of_not_gt (fun hyx => hB ⟨y, hy, hyx⟩)
      rw [card_hammersleyUpdate_of_no_right A x hxA hA',
        card_hammersleyUpdate_of_no_right B x hx hB']
      omega


/-- A coupled update strictly reduces the particle-count gap when only the
larger configuration has a particle to the right. -/
theorem hammersleyUpdate_card_gap_lt {α : Type} [LinearOrder α]
    {A B : Finset α} (hAB : A ⊆ B) (x : α) (hx : x ∉ B)
    (hA : ∀ y ∈ A, y ≤ x) (hB : ∃ y ∈ B, x < y) :
    (hammersleyUpdate B x).card - (hammersleyUpdate A x).card < B.card - A.card := by
  classical
  have hxA : x ∉ A := fun h => hx (hAB h)
  obtain ⟨y, hyB, hxy⟩ := hB
  have hyA : y ∉ A := fun hy => (not_lt_of_ge (hA y hy)) hxy
  have hproper : A ⊂ B := Finset.ssubset_iff.mpr
    ⟨y, hyA, Finset.insert_subset hyB hAB⟩
  have hcard := Finset.card_lt_card hproper
  rw [card_hammersleyUpdate_of_no_right A x hxA hA,
    card_hammersleyUpdate_of_exists_right B x hx ⟨y, hyB, hxy⟩]
  omega


/-- The number of unmatched particles equals the size of the union minus
the size of the intersection. -/
theorem card_unmatched_eq_union_sub_inter {α : Type} [DecidableEq α]
    (A B : Finset α) :
    (A \ B).card + (B \ A).card = (A ∪ B).card - (A ∩ B).card := by
  have hsum := Finset.card_union_add_card_inter A B
  have hA : (A ∩ B).card ≤ A.card := Finset.card_le_card Finset.inter_subset_left
  have hB : (A ∩ B).card ≤ B.card := Finset.card_le_card Finset.inter_subset_right
  rw [Finset.card_sdiff, Finset.card_sdiff, Finset.inter_comm B A]
  omega

/-- A shared fresh update cannot increase the number of unmatched particles
in two finite configurations. -/
theorem hammersleyUpdate_unmatched_le {α : Type} [LinearOrder α]
    (A B : Finset α) (x : α) (hx : x ∉ A ∪ B) :
    (hammersleyUpdate A x \ hammersleyUpdate B x).card +
      (hammersleyUpdate B x \ hammersleyUpdate A x).card ≤
        (A \ B).card + (B \ A).card := by
  classical
  have hI : A ∩ B ⊆ A ∪ B := Finset.Subset.trans Finset.inter_subset_left Finset.subset_union_left
  have hgap := hammersleyUpdate_card_gap_le hI x hx
  have hu : hammersleyUpdate A x ∪ hammersleyUpdate B x ⊆ hammersleyUpdate (A ∪ B) x :=
    Finset.union_subset (hammersleyUpdate_mono Finset.subset_union_left x)
      (hammersleyUpdate_mono Finset.subset_union_right x)
  have hi : hammersleyUpdate (A ∩ B) x ⊆ hammersleyUpdate A x ∩ hammersleyUpdate B x :=
    Finset.subset_inter (hammersleyUpdate_mono Finset.inter_subset_left x)
      (hammersleyUpdate_mono Finset.inter_subset_right x)
  have hu' := Finset.card_le_card hu
  have hi' := Finset.card_le_card hi
  rw [card_unmatched_eq_union_sub_inter, card_unmatched_eq_union_sub_inter]
  omega


/-- If a particle is first to the right of an update, the update replaces it. -/
theorem hammersleyUpdate_eq_of_first {α : Type} [LinearOrder α]
    (A : Finset α) (x a : α) (ha : a ∈ A) (hxa : x < a)
    (hfirst : ∀ b ∈ A, x < b → a ≤ b) :
    hammersleyUpdate A x = insert x (A.erase a) := by
  classical
  let R := A.filter (fun y => x < y)
  have haR : a ∈ R := Finset.mem_filter.mpr ⟨ha, hxa⟩
  have hR : R.Nonempty := ⟨a, haR⟩
  have hmin : R.min' hR = a := by
    apply le_antisymm (Finset.min'_le R a haR)
    apply Finset.le_min' R
    intro b hb
    have hb' := Finset.mem_filter.mp hb
    exact hfirst b hb'.1 hb'.2
  change (if h : R.Nonempty then insert x (A.erase (R.min' h)) else insert x A) = _
  rw [dif_pos hR, hmin]

/-- A shared fresh update matches two unmatched particles when they are
respectively first to the right in the two configurations. -/
theorem hammersleyUpdate_unmatched_drop_two {α : Type} [LinearOrder α]
    (A B : Finset α) (x a b : α) (hxA : x ∉ A) (hxB : x ∉ B)
    (haA : a ∈ A) (haB : a ∉ B) (hbB : b ∈ B) (hbA : b ∉ A)
    (hxa : x < a) (hxb : x < b)
    (hfirstA : ∀ y ∈ A, x < y → a ≤ y)
    (hfirstB : ∀ y ∈ B, x < y → b ≤ y) :
    (hammersleyUpdate A x \ hammersleyUpdate B x).card +
      (hammersleyUpdate B x \ hammersleyUpdate A x).card + 2 =
        (A \ B).card + (B \ A).card := by
  classical
  rw [hammersleyUpdate_eq_of_first A x a haA hxa hfirstA,
    hammersleyUpdate_eq_of_first B x b hbB hxb hfirstB]
  have hdiffA : insert x (A.erase a) \ insert x (B.erase b) = (A \ B).erase a := by
    ext z
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
    constructor
    · rintro ⟨hz | ⟨hza, hzA⟩, hn⟩
      · exact (hn (Or.inl hz)).elim
      · refine ⟨hza, hzA, ?_⟩
        intro hzB
        have hzb : z ≠ b := fun h => hbA (h ▸ hzA)
        exact hn (Or.inr ⟨hzb, hzB⟩)
    · rintro ⟨hza, hzA, hzB⟩
      refine ⟨Or.inr ⟨hza, hzA⟩, ?_⟩
      rintro (hzx | ⟨_, hzB'⟩)
      · exact hxA (hzx ▸ hzA)
      · exact hzB hzB'
  have hdiffB : insert x (B.erase b) \ insert x (A.erase a) = (B \ A).erase b := by
    ext z
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
    constructor
    · rintro ⟨hz | ⟨hzb, hzB⟩, hn⟩
      · exact (hn (Or.inl hz)).elim
      · refine ⟨hzb, hzB, ?_⟩
        intro hzA
        have hza : z ≠ a := fun h => haB (h ▸ hzB)
        exact hn (Or.inr ⟨hza, hzA⟩)
    · rintro ⟨hzb, hzB, hzA⟩
      refine ⟨Or.inr ⟨hzb, hzB⟩, ?_⟩
      rintro (hzx | ⟨_, hzA'⟩)
      · exact hxB (hzx ▸ hzB)
      · exact hzA hzA'
  have ha : a ∈ A \ B := Finset.mem_sdiff.mpr ⟨haA, haB⟩
  have hb : b ∈ B \ A := Finset.mem_sdiff.mpr ⟨hbB, hbA⟩
  have hca : 0 < (A \ B).card := Finset.card_pos.mpr ⟨a, ha⟩
  have hcb : 0 < (B \ A).card := Finset.card_pos.mpr ⟨b, hb⟩
  rw [hdiffA, hdiffB, Finset.card_erase_of_mem ha, Finset.card_erase_of_mem hb]
  omega


/-- At the update point, the particles at or to its left are the old ones
plus the new particle. -/
theorem hammersleyUpdate_filter_le_self {α : Type} [LinearOrder α]
    (A : Finset α) (x : α) :
    (hammersleyUpdate A x).filter (fun y => y ≤ x) =
      insert x (A.filter (fun y => y ≤ x)) := by
  classical
  let R := A.filter (fun y => x < y)
  by_cases hR : R.Nonempty
  · have hxR : x < R.min' hR := (Finset.mem_filter.mp (Finset.min'_mem R hR)).2
    change (if h : R.Nonempty then insert x (A.erase (R.min' h)) else insert x A).filter
      (fun y => y ≤ x) = _
    rw [dif_pos hR]
    ext y
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_erase]
    constructor
    · rintro ⟨hyx | ⟨_, hyA⟩, hy⟩
      · exact Or.inl hyx
      · exact Or.inr ⟨hyA, hy⟩
    · rintro (rfl | ⟨hyA, hy⟩)
      · exact ⟨Or.inl rfl, le_rfl⟩
      · have hym : y ≠ R.min' hR := fun he => (not_lt_of_ge (he ▸ hy)) hxR
        exact ⟨Or.inr ⟨hym, hyA⟩, hy⟩
  · change (if h : R.Nonempty then insert x (A.erase (R.min' h)) else insert x A).filter
      (fun y => y ≤ x) = _
    rw [dif_neg hR, Finset.filter_insert]
    simp

/-- A fresh update increases the number of particles at or to its left by one. -/
theorem card_hammersleyUpdate_filter_le_self {α : Type} [LinearOrder α]
    (A : Finset α) (x : α) (hx : x ∉ A) :
    ((hammersleyUpdate A x).filter (fun y => y ≤ x)).card =
      (A.filter (fun y => y ≤ x)).card + 1 := by
  rw [hammersleyUpdate_filter_le_self, Finset.card_insert_of_notMem]
  intro h
  exact hx (Finset.mem_filter.mp h).1


/-- A fresh update does not decrease the number of particles at or to the
left of any fixed point. -/
theorem card_filter_le_hammersleyUpdate {α : Type} [LinearOrder α]
    (A : Finset α) (x r : α) (hx : x ∉ A) :
    (A.filter (fun y => y ≤ r)).card ≤
      ((hammersleyUpdate A x).filter (fun y => y ≤ r)).card := by
  classical
  let R := A.filter (fun y => x < y)
  by_cases hR : R.Nonempty
  · have hmA : R.min' hR ∈ A := (Finset.mem_filter.mp (Finset.min'_mem R hR)).1
    have hxm : x < R.min' hR := (Finset.mem_filter.mp (Finset.min'_mem R hR)).2
    have hup : hammersleyUpdate A x = insert x (A.erase (R.min' hR)) := by
      change (if h : R.Nonempty then insert x (A.erase (R.min' h)) else insert x A) = _
      rw [dif_pos hR]
    by_cases hmr : R.min' hR ≤ r
    · have hxr : x ≤ r := hxm.le.trans hmr
      have hm : R.min' hR ∈ A.filter (fun y => y ≤ r) := Finset.mem_filter.mpr ⟨hmA, hmr⟩
      have hx' : x ∉ (A.filter (fun y => y ≤ r)).erase (R.min' hR) := by
        intro h
        exact hx (Finset.mem_filter.mp (Finset.mem_of_mem_erase h)).1
      have hcard : 0 < (A.filter (fun y => y ≤ r)).card := Finset.card_pos.mpr ⟨_, hm⟩
      rw [hup, Finset.filter_insert, if_pos hxr, Finset.filter_erase,
        Finset.card_insert_of_notMem hx', Finset.card_erase_of_mem hm]
      omega
    · apply Finset.card_le_card
      intro y hy
      have hy' := Finset.mem_filter.mp hy
      have hym : y ≠ R.min' hR := fun h => hmr (h ▸ hy'.2)
      apply Finset.mem_filter.mpr
      refine ⟨?_, hy'.2⟩
      rw [hup]
      exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hym, hy'.1⟩)
  · have hup : hammersleyUpdate A x = insert x A := by
      change (if h : R.Nonempty then insert x (A.erase (R.min' h)) else insert x A) = _
      rw [dif_neg hR]
    apply Finset.card_le_card
    rw [hup]
    exact Finset.filter_subset_filter _ (Finset.subset_insert x A)


/-- A fresh update preserves the particle count at or to the left of any
existing particle. -/
theorem hammersleyUpdate_filter_le_existing {α : Type} [LinearOrder α]
    (A : Finset α) (x y : α) (hx : x ∉ A) (hy : y ∈ A) :
    ((hammersleyUpdate A x).filter (fun z => z ≤ y)).card =
      (A.filter (fun z => z ≤ y)).card := by
  classical
  let R := A.filter (fun z => x < z)
  have hxyne : x ≠ y := fun h => hx (h ▸ hy)
  by_cases hR : R.Nonempty
  · have hxm : x < R.min' hR := (Finset.mem_filter.mp (Finset.min'_mem R hR)).2
    have hmA : R.min' hR ∈ A := (Finset.mem_filter.mp (Finset.min'_mem R hR)).1
    have hup : hammersleyUpdate A x = insert x (A.erase (R.min' hR)) := by
      change (if h : R.Nonempty then insert x (A.erase (R.min' h)) else insert x A) = _
      rw [dif_pos hR]
    by_cases hxy : x ≤ y
    · have hxylt : x < y := lt_of_le_of_ne hxy hxyne
      have hyR : y ∈ R := Finset.mem_filter.mpr ⟨hy, hxylt⟩
      have hmy : R.min' hR ≤ y := Finset.min'_le R y hyR
      have hm : R.min' hR ∈ A.filter (fun z => z ≤ y) := Finset.mem_filter.mpr ⟨hmA, hmy⟩
      have hx' : x ∉ (A.filter (fun z => z ≤ y)).erase (R.min' hR) := by
        intro h
        exact hx (Finset.mem_filter.mp (Finset.mem_of_mem_erase h)).1
      have hcard : 0 < (A.filter (fun z => z ≤ y)).card := Finset.card_pos.mpr ⟨_, hm⟩
      rw [hup, Finset.filter_insert, if_pos hxy, Finset.filter_erase,
        Finset.card_insert_of_notMem hx', Finset.card_erase_of_mem hm]
      omega
    · have hmy : ¬ R.min' hR ≤ y := not_le.mpr (lt_trans (lt_of_not_ge hxy) hxm)
      have hm : R.min' hR ∉ A.filter (fun z => z ≤ y) := by
        intro h
        exact hmy (Finset.mem_filter.mp h).2
      rw [hup, Finset.filter_insert, if_neg hxy, Finset.filter_erase,
        Finset.erase_eq_of_notMem hm]
  · have hup : hammersleyUpdate A x = insert x A := by
      change (if h : R.Nonempty then insert x (A.erase (R.min' h)) else insert x A) = _
      rw [dif_neg hR]
    have hxy : ¬ x ≤ y := by
      intro h
      have hxylt : x < y := lt_of_le_of_ne h hxyne
      exact hR ⟨y, Finset.mem_filter.mpr ⟨hy, hxylt⟩⟩
    rw [hup, Finset.filter_insert, if_neg hxy]


/-- When a fresh update replaces the first particle to its right, the new
particle has the former particle's rank. -/
theorem hammersleyUpdate_new_rank_of_first {α : Type} [LinearOrder α]
    (A : Finset α) (x a : α) (hx : x ∉ A) (ha : a ∈ A) (hxa : x < a)
    (hfirst : ∀ b ∈ A, x < b → a ≤ b) :
    ((hammersleyUpdate A x).filter (fun y => y ≤ x)).card =
      (A.filter (fun y => y ≤ a)).card := by
  classical
  have hfilter : A.filter (fun y => y ≤ a) = insert a (A.filter (fun y => y ≤ x)) := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_insert]
    constructor
    · rintro ⟨hyA, hya⟩
      by_cases hyx : y ≤ x
      · exact Or.inr ⟨hyA, hyx⟩
      · have hay : a ≤ y := hfirst y hyA (lt_of_not_ge hyx)
        exact Or.inl (le_antisymm hya hay)
    · rintro (rfl | ⟨hyA, hyx⟩)
      · exact ⟨ha, le_rfl⟩
      · exact ⟨hyA, hyx.trans hxa.le⟩
  have hnot : a ∉ A.filter (fun y => y ≤ x) := by
    intro h
    exact (not_le_of_gt hxa) (Finset.mem_filter.mp h).2
  rw [card_hammersleyUpdate_filter_le_self A x hx, hfilter,
    Finset.card_insert_of_notMem hnot]

/-- The configuration after a finite list of successive update points. -/
noncomputable def hammersleyEvolve {α : Type} [LinearOrder α]
    (A : Finset α) (points : List α) : Finset α :=
  points.foldl hammersleyUpdate A

/-- Coupled finite evolutions preserve inclusion at every time. -/
theorem hammersleyEvolve_mono {α : Type} [LinearOrder α]
    {A B : Finset α} (hAB : A ⊆ B) (points : List α) :
    hammersleyEvolve A points ⊆ hammersleyEvolve B points := by
  induction points generalizing A B with
  | nil => exact hAB
  | cons x xs ih =>
    exact ih (hammersleyUpdate_mono hAB x)

/-- For distinct fresh update points, the number of particles to the left
of a fixed threshold is nondecreasing over a finite evolution. -/
theorem card_filter_le_hammersleyEvolve {α : Type} [LinearOrder α]
    (A : Finset α) (points : List α) (r : α) (hnd : points.Nodup)
    (hfresh : ∀ x ∈ points, x ∉ A) :
    (A.filter (fun y => y ≤ r)).card ≤
      ((hammersleyEvolve A points).filter (fun y => y ≤ r)).card := by
  classical
  induction points generalizing A with
  | nil => exact le_rfl
  | cons x xs ih =>
    have hx : x ∉ A := hfresh x (by simp)
    have hnd' := List.nodup_cons.mp hnd
    have hfresh' : ∀ y ∈ xs, y ∉ hammersleyUpdate A x := by
      intro y hy hy'
      have hmem := hammersleyUpdate_subset_insert A x hy'
      rcases Finset.mem_insert.mp hmem with hyx | hyA
      · exact hnd'.1 (hyx ▸ hy)
      · exact hfresh y (List.mem_cons_of_mem x hy) hyA
    change (A.filter (fun y => y ≤ r)).card ≤
      ((hammersleyEvolve (hammersleyUpdate A x) xs).filter (fun y => y ≤ r)).card
    exact (card_filter_le_hammersleyUpdate A x r hx).trans (ih _ hnd'.2 hfresh')

/-- Every increasing subsequence of fresh updates forces at least its length
many particles below an upper threshold, in addition to the particles initially
below a lower threshold. -/
theorem hammersleyEvolve_increasing_sublist_bound {α : Type} [LinearOrder α]
    (A : Finset α) (selected points : List α) (hsub : selected.Sublist points)
    (hinc : selected.Pairwise (· < ·)) (hnd : points.Nodup)
    (hfresh : ∀ x ∈ points, x ∉ A) (lo hi : α) (hlohi : lo ≤ hi)
    (hlower : ∀ x ∈ selected, lo < x) (hupper : ∀ x ∈ selected, x ≤ hi) :
    (A.filter (fun y => y ≤ lo)).card + selected.length ≤
      ((hammersleyEvolve A points).filter (fun y => y ≤ hi)).card := by
  classical
  induction hsub generalizing A lo hi with
  | slnil =>
    simp only [List.length_nil, Nat.add_zero]
    change (A.filter (fun y => y ≤ lo)).card ≤ (A.filter (fun y => y ≤ hi)).card
    apply Finset.card_le_card
    intro y hy
    have hy' := Finset.mem_filter.mp hy
    exact Finset.mem_filter.mpr ⟨hy'.1, hy'.2.trans hlohi⟩
  | @cons selected points x hsub ih =>
    have hx : x ∉ A := hfresh x (by simp)
    have hnd' := List.nodup_cons.mp hnd
    have hfresh' : ∀ y ∈ points, y ∉ hammersleyUpdate A x := by
      intro y hy hy'
      have hmem := hammersleyUpdate_subset_insert A x hy'
      rcases Finset.mem_insert.mp hmem with hyx | hyA
      · exact hnd'.1 (hyx ▸ hy)
      · exact hfresh y (List.mem_cons_of_mem x hy) hyA
    have hstep := card_filter_le_hammersleyUpdate A x lo hx
    have hrest := ih (hammersleyUpdate A x) hinc hnd'.2 hfresh' lo hi hlohi hlower hupper
    change (A.filter (fun y => y ≤ lo)).card + selected.length ≤
      ((hammersleyEvolve (hammersleyUpdate A x) points).filter (fun y => y ≤ hi)).card
    omega
  | @cons_cons selected points x hsub ih =>
    have hx : x ∉ A := hfresh x (by simp)
    have hnd' := List.nodup_cons.mp hnd
    have hfresh' : ∀ y ∈ points, y ∉ hammersleyUpdate A x := by
      intro y hy hy'
      have hmem := hammersleyUpdate_subset_insert A x hy'
      rcases Finset.mem_insert.mp hmem with hyx | hyA
      · exact hnd'.1 (hyx ▸ hy)
      · exact hfresh y (List.mem_cons_of_mem x hy) hyA
    have hxhi : x ≤ hi := hupper x (by simp)
    have hlox : lo < x := hlower x (by simp)
    have hpair := List.pairwise_cons.mp hinc
    have htailupper : ∀ y ∈ selected, y ≤ hi := fun y hy => hupper y (List.mem_cons_of_mem x hy)
    have hsubset : A.filter (fun y => y ≤ lo) ⊆ A.filter (fun y => y ≤ x) := by
      intro y hy
      have hy' := Finset.mem_filter.mp hy
      exact Finset.mem_filter.mpr ⟨hy'.1, hy'.2.trans hlox.le⟩
    have hbase := Finset.card_le_card hsubset
    have hstep := card_hammersleyUpdate_filter_le_self A x hx
    have hrest := ih (hammersleyUpdate A x) hpair.2 hnd'.2 hfresh' x hi hxhi hpair.1 htailupper
    change (A.filter (fun y => y ≤ lo)).card + (x :: selected).length ≤
      ((hammersleyEvolve (hammersleyUpdate A x) points).filter (fun y => y ≤ hi)).card
    simp only [List.length_cons] at *
    omega

/-- An increasing subsequence of distinct update points has length at
most the number of particles after the finite evolution. -/
theorem increasing_sublist_length_le_hammersleyEvolve_card
    {α : Type} [LinearOrder α] [NoMinOrder α]
    (selected points : List α) (hsub : selected.Sublist points)
    (hinc : selected.Pairwise (· < ·)) (hnd : points.Nodup) :
    selected.length ≤ (hammersleyEvolve ∅ points).card := by
  classical
  by_cases hempty : selected = []
  · simp [hempty]
  · let S := selected.toFinset
    have hS : S.Nonempty := by
      obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil selected hempty
      exact ⟨x, List.mem_toFinset.mpr hx⟩
    obtain ⟨lo, hlo⟩ := exists_lt (S.min' hS)
    let hi := S.max' hS
    have hbound (x : α) (hx : x ∈ selected) : lo < x ∧ x ≤ hi := by
      have hxS : x ∈ S := List.mem_toFinset.mpr hx
      have hmin : S.min' hS ≤ x := Finset.min'_le S x hxS
      have hmax : x ≤ S.max' hS := Finset.le_max' S x hxS
      exact ⟨hlo.trans_le hmin, hmax⟩
    have hlohi : lo ≤ hi := by
      obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil selected hempty
      exact ((hbound x hx).1.le).trans ((hbound x hx).2)
    have h := hammersleyEvolve_increasing_sublist_bound ∅ selected points hsub hinc hnd
      (by simp) lo hi hlohi (fun x hx => (hbound x hx).1) (fun x hx => (hbound x hx).2)
    have h' : selected.length ≤ ((hammersleyEvolve ∅ points).filter (fun y => y ≤ hi)).card := by
      simpa using h
    exact h'.trans (Finset.card_le_card (Finset.filter_subset _ _))

end ParetoPeeling
