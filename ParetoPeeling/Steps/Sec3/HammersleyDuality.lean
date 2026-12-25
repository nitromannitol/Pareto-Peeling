import ParetoPeeling.Steps.Sec3.HammersleyUpdate

/-! # Time reversal of a Hammersley update

Recording the removed particle gives a reversible local transformation: the
reverse update moves the nearest particle on the left back to its old position.
-/

namespace ParetoPeeling

/-- A reverse update moves the nearest particle on the left to the update
point, or inserts a particle when there is no particle on the left. -/
noncomputable def hammersleyReverseUpdate {α : Type} [LinearOrder α]
    (A : Finset α) (x : α) : Finset α :=
  hammersleyUpdate (α := αᵒᵈ) A x

/-- A fresh update that moves a particle is reversed by updating at the
particle's former location in the opposite order. -/
theorem hammersleyReverseUpdate_update_of_first {α : Type} [LinearOrder α]
    (A : Finset α) (x a : α) (hx : x ∉ A) (ha : a ∈ A) (hxa : x < a)
    (hfirst : ∀ b ∈ A, x < b → a ≤ b) :
    hammersleyReverseUpdate (hammersleyUpdate A x) a = A := by
  classical
  have hupdate := hammersleyUpdate_eq_of_first A x a ha hxa hfirst
  have hxmem : x ∈ insert x (A.erase a) := Finset.mem_insert_self _ _
  have hlast : ∀ b ∈ insert x (A.erase a), b < a → b ≤ x := by
    intro b hb hba
    rcases Finset.mem_insert.mp hb with rfl | hb
    · exact le_rfl
    · have hbA := Finset.mem_of_mem_erase hb
      by_contra h
      have hxb : x < b := lt_of_not_ge h
      exact (not_le_of_gt hba) (hfirst b hbA hxb)
  have hreverse := hammersleyUpdate_eq_of_first (α := αᵒᵈ)
    (insert x (A.erase a)) a x hxmem hxa hlast
  rw [hupdate]
  change hammersleyUpdate (α := αᵒᵈ) (insert x (A.erase a)) a = A
  rw [hreverse]
  change insert a ((insert x (A.erase a)).erase x) = A
  have hx' : x ∉ A.erase a := fun h => hx (Finset.mem_of_mem_erase h)
  rw [Finset.erase_insert hx']
  exact Finset.insert_erase ha

/-- A moved particle leaves its former position empty, and its new position
is the nearest particle on the left of that former position. -/
theorem hammersleyUpdate_first_transition {α : Type} [LinearOrder α]
    (A : Finset α) (x a : α) (ha : a ∈ A) (hxa : x < a)
    (hfirst : ∀ b ∈ A, x < b → a ≤ b) :
    a ∉ hammersleyUpdate A x ∧ x ∈ hammersleyUpdate A x ∧
      ∀ b ∈ hammersleyUpdate A x, b < a → b ≤ x := by
  classical
  rw [hammersleyUpdate_eq_of_first A x a ha hxa hfirst]
  refine ⟨?_, Finset.mem_insert_self _ _, ?_⟩
  · simp [ne_of_gt hxa]
  · intro b hb hba
    rcases Finset.mem_insert.mp hb with rfl | hb
    · exact le_rfl
    · have hbA := Finset.mem_of_mem_erase hb
      by_contra h
      exact (not_le_of_gt hba) (hfirst b hbA (lt_of_not_ge h))

/-- The reverse update is itself reversed by a forward update at the old
position, provided that it moved the nearest particle from the left. -/
theorem hammersleyUpdate_reverseUpdate_of_last {α : Type} [LinearOrder α]
    (A : Finset α) (a x : α) (ha : a ∉ A) (hx : x ∈ A) (hxa : x < a)
    (hlast : ∀ b ∈ A, b < a → b ≤ x) :
    hammersleyUpdate (hammersleyReverseUpdate A a) x = A := by
  exact hammersleyReverseUpdate_update_of_first (α := αᵒᵈ) A a x ha hx hxa hlast

end ParetoPeeling

namespace ParetoPeeling

/-- A particle configuration, a fresh update location, and the first particle
to the right of that location. -/
def HammersleyMove (α : Type) [LinearOrder α] :=
  {p : Finset α × α × α // p.2.1 ∉ p.1 ∧ p.2.2 ∈ p.1 ∧ p.2.1 < p.2.2 ∧
    ∀ b ∈ p.1, p.2.1 < b → p.2.2 ≤ b}

/-- A configuration, a fresh update location, and the first particle to its
left, for a right-moving update. -/
def HammersleyReverseMove (α : Type) [LinearOrder α] :=
  {p : Finset α × α × α // p.2.1 ∉ p.1 ∧ p.2.2 ∈ p.1 ∧ p.2.2 < p.2.1 ∧
    ∀ b ∈ p.1, b < p.2.1 → b ≤ p.2.2}

/-- Moving a particle left and recording its old position is a bijection with
the corresponding right-moving update. -/
noncomputable def hammersleyMoveEquiv (α : Type) [LinearOrder α] :
    HammersleyMove α ≃ HammersleyReverseMove α where
  toFun p := by
    rcases p with ⟨⟨A, x, a⟩, hx, ha, hxa, hfirst⟩
    have h := hammersleyUpdate_first_transition A x a ha hxa hfirst
    exact ⟨⟨hammersleyUpdate A x, a, x⟩, h.1, h.2.1, hxa, h.2.2⟩
  invFun p := by
    rcases p with ⟨⟨A, a, x⟩, ha, hx, hxa, hlast⟩
    have h := hammersleyUpdate_first_transition (α := αᵒᵈ) A a x hx hxa hlast
    change x ∉ hammersleyReverseUpdate A a ∧ a ∈ hammersleyReverseUpdate A a ∧
      ∀ b ∈ hammersleyReverseUpdate A a, x < b → a ≤ b at h
    exact ⟨⟨hammersleyReverseUpdate A a, x, a⟩, h.1, h.2.1, hxa, h.2.2⟩
  left_inv p := by
    rcases p with ⟨⟨A, x, a⟩, hx, ha, hxa, hfirst⟩
    apply Subtype.ext
    change (hammersleyReverseUpdate (hammersleyUpdate A x) a, x, a) = (A, x, a)
    rw [hammersleyReverseUpdate_update_of_first A x a hx ha hxa hfirst]
  right_inv p := by
    rcases p with ⟨⟨A, a, x⟩, ha, hx, hxa, hlast⟩
    apply Subtype.ext
    change (hammersleyUpdate (hammersleyReverseUpdate A a) x, a, x) = (A, a, x)
    rw [hammersleyUpdate_reverseUpdate_of_last A a x ha hx hxa hlast]

end ParetoPeeling
