import ParetoPeeling.Steps.Thm81.PoissonCellSelector
import ParetoPeeling.Steps.Thm81.TrialChainCertificate

/-! Reconstructing a point cloud from singleton-cell outputs. -/

open Set
open scoped ENNReal

namespace ParetoPeeling.HigherDim

/-- Lift a point relation to point-or-empty trial outputs. -/
def trialOutputRel {β : Type*} (r : β → β → Prop) : (β ⊕ Unit) → (β ⊕ Unit) → Prop
  | .inl x, .inl y => r x y
  | _, _ => False

/-- The retained outputs of a family of cells are exactly the original
cloud in the union of those cells when no cell contains two points. -/
theorem singletonCellOutput_cloud_eq {ι β : Type*} (A : Set β) (C : ι → Set β)
    (hcount : ∀ i, (A ∩ C i).encard ≤ 1) :
    trialCloud (Set.range (Sum.inl : β → β ⊕ Unit))
        (fun i => singletonCellOutput (A ∩ C i)) =
      Sum.inl '' (A ∩ ⋃ i, C i) := by
  classical
  ext v
  constructor
  · rintro ⟨⟨i, hi⟩, ⟨z, rfl⟩⟩
    have hout : singletonCellOutput (A ∩ C i) ∈ Sum.inl '' ({z} : Set β) := by
      exact ⟨z, by simp, hi.symm⟩
    obtain ⟨_, z', ⟨hzA, hzC⟩, hz⟩ := (singletonCellOutput_inl_iff _ _).mp hout
    have hzz : z' = z := by simpa using hz
    subst z'
    exact ⟨z, ⟨hzA, Set.mem_iUnion.mpr ⟨i, hzC⟩⟩, rfl⟩
  · rintro ⟨z, ⟨hzA, hzC⟩, rfl⟩
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hzC
    have hne : (A ∩ C i).Nonempty := ⟨z, hzA, hi⟩
    have hone : (A ∩ C i).encard = 1 := by
      rcases Set.encard_le_one_iff_eq.mp (hcount i) with he | ⟨w, hw⟩
      · exact False.elim (hne.ne_empty he)
      · rw [hw, Set.encard_singleton]
    have hout := (singletonCellOutput_inl_iff (A ∩ C i) ({z} : Set β)).mpr
      ⟨hone, ⟨z, ⟨hzA, hi⟩, by simp⟩⟩
    have heq : singletonCellOutput (A ∩ C i) = Sum.inl z := by simpa using hout
    exact ⟨⟨i, heq⟩, ⟨z, rfl⟩⟩

/-- On the no-collision event the finite-trial rank equals the chain height
of the original cloud restricted to the cell union. -/
theorem singletonCellOutput_trialChainRank_eq {ι β : Type*} [Fintype ι]
    (r : β → β → Prop) (A : Set β) (C : ι → Set β)
    (hcount : ∀ i, (A ∩ C i).encard ≤ 1) :
    trialChainRank (trialOutputRel r) (Set.range (Sum.inl : β → β ⊕ Unit))
      (fun i => singletonCellOutput (A ∩ C i)) =
      ((A ∩ ⋃ i, C i).chainHeight r).toNat := by
  let e : r ↪r trialOutputRel r :=
    ⟨⟨Sum.inl, Sum.inl_injective⟩, by intros; rfl⟩
  unfold trialChainRank
  rw [singletonCellOutput_cloud_eq A C hcount]
  simpa [e] using congrArg ENat.toNat (Set.chainHeight_eq_of_relEmbedding (A ∩ ⋃ i, C i) e)

end ParetoPeeling.HigherDim
