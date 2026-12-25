import ParetoPeeling.Steps.Thm81.TrialChainCertificate

/-! Measurability of finite-trial longest-chain events. -/

open Set MeasureTheory
open scoped ENNReal

namespace ParetoPeeling.HigherDim

/-- A finite-trial chain reaches level `n` precisely when `n` distinct trial
indices select distinct, pairwise comparable retained values. -/
theorem le_trialChainRank_iff {ι β : Type*} [Fintype ι]
    (r : β → β → Prop) (D : Set β) (x : ι → β) (n : ℕ) :
    n ≤ trialChainRank r D x ↔ ∃ f : Fin n → ι,
      (∀ i, x (f i) ∈ D) ∧ Function.Injective (x ∘ f) ∧
      IsChain r (Set.range (x ∘ f)) := by
  classical
  have hfinite : (trialCloud D x).Finite := (Set.finite_range x).subset inter_subset_left
  have htop := Set.chainHeight_ne_top_of_finite (trialCloud D x) r hfinite
  constructor
  · intro hn
    have hn' : (n : ℕ∞) ≤ (trialCloud D x).chainHeight r := by
      have h := ENat.coe_le_coe.mpr hn
      simpa [trialChainRank, ENat.coe_toNat htop] using h
    obtain ⟨C, hC, hcard, hchain⟩ := Set.exists_isChain_of_le_chainHeight n hn'
    have hCf : C.Finite := Set.finite_of_encard_eq_coe hcard
    letI : Fintype C := hCf.fintype
    have hcard' : Fintype.card C = n := by
      exact_mod_cast (Set.coe_fintypeCard (s := C)).trans hcard
    let e : Fin n ≃ C := (Fintype.equivFinOfCardEq hcard').symm
    have hex : ∀ z : C, ∃ i : ι, x i = z := fun z => (hC z.property).1
    choose pick hpick using hex
    refine ⟨fun i => pick (e i), ?_, ?_, ?_⟩
    · intro i
      rw [hpick]
      exact (hC (e i).property).2
    · intro i j hij
      apply e.injective
      apply Subtype.ext
      simpa only [Function.comp_apply, hpick] using hij
    · have hrange : Set.range (x ∘ fun i => pick (e i)) = C := by
        ext z
        constructor
        · rintro ⟨i, rfl⟩
          simp only [Function.comp_apply, hpick]
          exact (e i).property
        · intro hz
          refine ⟨e.symm ⟨z, hz⟩, ?_⟩
          simp only [Function.comp_apply, hpick, Equiv.apply_symm_apply]
      rwa [hrange]
  · rintro ⟨f, hD, hinj, hchain⟩
    have hsub : Set.range (x ∘ f) ⊆ trialCloud D x := by
      rintro z ⟨i, rfl⟩
      exact ⟨⟨f i, rfl⟩, hD i⟩
    have hc := Set.encard_le_chainHeight_of_isChain (trialCloud D x) _ hsub hchain
    have he : (Set.range (x ∘ f)).encard = (n : ℕ∞) := by
      rw [← Set.image_univ, hinj.encard_image]
      simp
    rw [he] at hc
    simpa [trialChainRank] using ENat.toNat_le_toNat hc htop

/-- The longest-chain rank of finitely many trials is measurable whenever
retention, equality, and the comparison relation are measurable. -/
theorem measurable_trialChainRank {ι β : Type*} [Fintype ι] [MeasurableSpace β]
    (r : β → β → Prop) (D : Set β) (hD : MeasurableSet D)
    (hdiag : MeasurableSet {p : β × β | p.1 = p.2})
    (hr : MeasurableSet {p : β × β | r p.1 p.2}) :
    Measurable (trialChainRank r D : (ι → β) → ℕ) := by
  classical
  intro V hV
  have hlevel : ∀ n : ℕ, MeasurableSet {x : ι → β | n ≤ trialChainRank r D x} := by
    intro n
    let Q (f : Fin n → ι) (i j : Fin n) : Set (ι → β) :=
      {x | x (f i) ≠ x (f j) ∧ (r (x (f i)) (x (f j)) ∨ r (x (f j)) (x (f i)))}
    have hQ (f : Fin n → ι) (i j : Fin n) : MeasurableSet (Q f i j) := by
      have hm : Measurable (fun x : ι → β => (x (f i), x (f j))) :=
        (measurable_pi_apply (f i)).prodMk (measurable_pi_apply (f j))
      have hm' : Measurable (fun x : ι → β => (x (f j), x (f i))) :=
        (measurable_pi_apply (f j)).prodMk (measurable_pi_apply (f i))
      exact (hdiag.preimage hm).compl.inter ((hr.preimage hm).union (hr.preimage hm'))
    let E (f : Fin n → ι) : Set (ι → β) :=
      (⋂ i, {x | x (f i) ∈ D}) ∩ ⋂ i, ⋂ j, if i = j then univ else Q f i j
    have hE (f : Fin n → ι) : MeasurableSet (E f) := by
      refine (MeasurableSet.iInter fun i => hD.preimage (measurable_pi_apply (f i))).inter ?_
      apply MeasurableSet.iInter
      intro i
      apply MeasurableSet.iInter
      intro j
      split
      · exact MeasurableSet.univ
      · exact hQ f i j
    have heq : {x : ι → β | n ≤ trialChainRank r D x} = ⋃ f, E f := by
      ext x
      simp only [mem_setOf_eq, mem_iUnion, E, mem_inter_iff, mem_iInter]
      rw [le_trialChainRank_iff]
      constructor
      · rintro ⟨f, hfD, hinj, hchain⟩
        refine ⟨f, hfD, ?_⟩
        intro i j
        by_cases hij : i = j
        · simp [hij]
        · have hne : x (f i) ≠ x (f j) := fun h => hij (hinj h)
          have hc := hchain (show x (f i) ∈ Set.range (x ∘ f) from ⟨i, rfl⟩)
            (show x (f j) ∈ Set.range (x ∘ f) from ⟨j, rfl⟩) hne
          simpa [hij, Q] using And.intro hne hc
      · rintro ⟨f, hfD, hf⟩
        refine ⟨f, hfD, ?_, ?_⟩
        · intro i j hij
          by_contra hne
          have := hf i j
          simp only [hne, ↓reduceIte, Q, mem_setOf_eq] at this
          exact this.1 hij
        · rintro u ⟨i, rfl⟩ v ⟨j, rfl⟩ hne
          have hij : i ≠ j := by
            intro h
            subst j
            exact hne rfl
          have := hf i j
          simp only [hij, ↓reduceIte, Q, mem_setOf_eq] at this
          exact this.2
    rw [heq]
    exact MeasurableSet.iUnion hE
  have hsingle (n : ℕ) : MeasurableSet {x : ι → β | trialChainRank r D x = n} := by
    have heq : {x : ι → β | trialChainRank r D x = n} =
        {x | n ≤ trialChainRank r D x} ∩ {x | n + 1 ≤ trialChainRank r D x}ᶜ := by
      ext x
      simp only [mem_setOf_eq, mem_inter_iff, mem_compl_iff]
      omega
    rw [heq]
    exact (hlevel n).inter (hlevel (n + 1)).compl
  have heq : (trialChainRank r D : (ι → β) → ℕ) ⁻¹' V =
      ⋃ n ∈ V, {x : ι → β | trialChainRank r D x = n} := by
    ext x
    simp
  rw [heq]
  exact MeasurableSet.iUnion fun n => MeasurableSet.iUnion fun _ => hsingle n

/-- Product concentration for finite-trial chains with measurable retention
and comparison, without a separate level-event measurability assumption. -/
theorem talagrand_trial_chain_level_bound_measurable
    (hTal : TalagrandProductConcentrationInput)
    (ι β : Type) [Fintype ι] [DecidableEq ι] [MeasurableSpace β] [DecidableEq β]
    (μ : ι → Measure β) [∀ i, IsProbabilityMeasure (μ i)]
    (r : β → β → Prop) (D : Set β) (hD : MeasurableSet D)
    (hdiag : MeasurableSet {p : β × β | p.1 = p.2})
    (hr : MeasurableSet {p : β × β | r p.1 p.2})
    (a b : ℕ) (ha : 0 < a) (hab : b ≤ a) :
    (Measure.pi μ {x | trialChainRank r D x ≤ b}).toReal *
        (Measure.pi μ {x | a ≤ trialChainRank r D x}).toReal ≤
      Real.exp (-(((a : ℝ) - b)^2) / (4 * a)) := by
  apply talagrand_trial_chain_level_bound hTal ι β μ r D a b ha hab
  exact (MeasurableSet.of_discrete : MeasurableSet {n : ℕ | n ≤ b}).preimage
    (measurable_trialChainRank r D hD hdiag hr)

end ParetoPeeling.HigherDim
