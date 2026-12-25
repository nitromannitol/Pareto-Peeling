import ParetoPeeling.Steps.Thm81.TalagrandTrialRank
import Mathlib.Order.Height

/-! Deletion certificates for longest chains of finitely many trials. -/

open Set MeasureTheory
open scoped ENNReal

namespace ParetoPeeling.HigherDim

/-- The cloud of retained trial values. Values outside `D` represent empty
trials (e.g. `none` when trial outputs have type `Option β`). -/
def trialCloud {ι β : Type*} (D : Set β) (x : ι → β) : Set β := Set.range x ∩ D

/-- The longest-chain rank of the cloud supplied by finitely many trials. -/
noncomputable def trialChainRank {ι β : Type*} (r : β → β → Prop)
    (D : Set β) (x : ι → β) : ℕ := ((trialCloud D x).chainHeight r).toNat

/-- A chain of `a` trial values can be certified by `a` distinct trial
indices, and unchanged indices retain a chain in every new configuration. -/
theorem trialChainRank_retention_certificate {ι β : Type*} [Fintype ι] [DecidableEq β]
    (r : β → β → Prop) (D : Set β) (x : ι → β) (a : ℕ)
    (ha : a ≤ trialChainRank r D x) :
    ∃ S : Finset ι, S.card = a ∧
      ∀ y, (S.filter fun i => x i = y i).card ≤ trialChainRank r D y := by
  classical
  have hfinite (z : ι → β) : (trialCloud D z).Finite :=
    (Set.finite_range z).subset inter_subset_left
  have htop (z : ι → β) : (trialCloud D z).chainHeight r ≠ ⊤ :=
    Set.chainHeight_ne_top_of_finite _ _ (hfinite z)
  have ha' : (a : ℕ∞) ≤ (trialCloud D x).chainHeight r := by
    have h := ENat.coe_le_coe.mpr ha
    simpa [trialChainRank, ENat.coe_toNat (htop x)] using h
  obtain ⟨C, hC, hcard, hchain⟩ := Set.exists_isChain_of_le_chainHeight a ha'
  have hCf : C.Finite := Set.finite_of_encard_eq_coe hcard
  letI : Fintype C := hCf.fintype
  have hex : ∀ z : C, ∃ i : ι, x i = z := by
    intro z
    obtain ⟨i, hi⟩ := (hC z.property).1
    exact ⟨i, hi⟩
  choose pick hpick using hex
  have hpinj : Function.Injective pick := by
    intro u v huv
    apply Subtype.ext
    rw [← hpick u, ← hpick v, huv]
  let S : Finset ι := Finset.univ.image pick
  have hS : S.card = a := by
    rw [show S.card = Fintype.card C from by simp [S, Finset.card_image_iff.mpr hpinj.injOn]]
    exact_mod_cast (Set.coe_fintypeCard (s := C)).trans hcard
  have hxin : Set.InjOn x (↑S : Set ι) := by
    intro i hi j hj hij
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hj
    apply congrArg pick
    apply Subtype.ext
    simpa [hpick] using hij
  refine ⟨S, hS, ?_⟩
  intro y
  let T := S.filter fun i => x i = y i
  have hsub : (↑(T.image x) : Set β) ⊆ trialCloud D y := by
    intro z hz
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hz
    have hiS : i ∈ S := (Finset.mem_filter.mp hi).1
    have hieq : x i = y i := (Finset.mem_filter.mp hi).2
    obtain ⟨u, _, hpi⟩ := Finset.mem_image.mp hiS
    have hu : x i ∈ C := by rw [← hpi, hpick]; exact u.property
    exact ⟨⟨i, hieq.symm⟩, (hC hu).2⟩
  have hsubC : (↑(T.image x) : Set β) ⊆ C := by
    intro z hz
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨u, _, hpi⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hi).1
    rw [← hpi, hpick]
    exact u.property
  have hc := Set.encard_le_chainHeight_of_isChain (trialCloud D y) _ hsub (hchain.mono hsubC)
  have hcardT : (T.image x).card = T.card := Finset.card_image_iff.mpr
    (hxin.mono (by intro i hi; exact (Finset.mem_filter.mp hi).1))
  rw [Set.encard_coe_eq_coe_finsetCard, hcardT] at hc
  have hnat := ENat.toNat_le_toNat hc (htop y)
  simpa [trialChainRank, T] using hnat

/-- Finite independent trials obey the longest-chain level-event bound.
The input is Talagrand's finite-product concentration inequality. -/
theorem talagrand_trial_chain_level_bound
    (hTal : TalagrandProductConcentrationInput)
    (ι β : Type) [Fintype ι] [DecidableEq ι] [MeasurableSpace β] [DecidableEq β]
    (μ : ι → Measure β) [∀ i, IsProbabilityMeasure (μ i)]
    (r : β → β → Prop) (D : Set β) (a b : ℕ) (ha : 0 < a) (hab : b ≤ a)
    (hA : MeasurableSet {x : ι → β | trialChainRank r D x ≤ b}) :
    (Measure.pi μ {x | trialChainRank r D x ≤ b}).toReal *
        (Measure.pi μ {x | a ≤ trialChainRank r D x}).toReal ≤
      Real.exp (-(((a : ℝ) - b)^2) / (4 * a)) := by
  apply talagrand_trial_rank_level_bound hTal ι (fun _ => β) μ
    (trialChainRank r D) a b ha hab hA
  exact fun x hx => trialChainRank_retention_certificate r D x a hx

end ParetoPeeling.HigherDim
