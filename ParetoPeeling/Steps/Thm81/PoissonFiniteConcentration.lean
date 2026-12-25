import ParetoPeeling.Steps.Thm81.TalagrandIndependentTrials
import ParetoPeeling.Steps.Thm81.PoissonTrialApproximation

/-! Concentration of Poisson chain height with a finite-cell collision error. -/

open Set MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

namespace ParetoPeeling.HigherDim

/-- The lifted point relation is measurable when the point relation is. -/
theorem measurableSet_trialOutputRel {β : Type*} [MeasurableSpace β]
    (r : β → β → Prop) (hr : MeasurableSet {p : β × β | r p.1 p.2}) :
    MeasurableSet {p : (β ⊕ Unit) × (β ⊕ Unit) | trialOutputRel r p.1 p.2} := by
  let e : β → β ⊕ Unit := Sum.inl
  have he : MeasurableEmbedding e := ⟨Sum.inl_injective, measurable_inl,
    fun _ hs => hs.inl_image⟩
  have himage := (he.prodMap he).measurableSet_image.mpr hr
  convert himage using 1
  ext ⟨x, y⟩
  cases x <;> cases y <;> simp [trialOutputRel, e, Prod.map]

/-- The equality relation on point-or-empty trials is measurable. -/
theorem measurableSet_trialOutputDiag {β : Type*} [MeasurableSpace β]
    (hdiag : MeasurableSet {p : β × β | p.1 = p.2}) :
    MeasurableSet {p : (β ⊕ Unit) × (β ⊕ Unit) | p.1 = p.2} := by
  let e : β → β ⊕ Unit := Sum.inl
  have he : MeasurableEmbedding e := ⟨Sum.inl_injective, measurable_inl,
    fun _ hs => hs.inl_image⟩
  have himage := (he.prodMap he).measurableSet_image.mpr hdiag
  have hm : MeasurableSet ({Sum.inr ()} : Set (β ⊕ Unit)) := by
    convert (measurableSet_singleton ()).inr_image using 1
    ext x
    cases x <;> simp
  have hsingle : MeasurableSet ({(Sum.inr (), Sum.inr ())} : Set ((β ⊕ Unit) × (β ⊕ Unit))) := by
    convert hm.prod hm using 1
    ext ⟨x, y⟩
    simp
  convert himage.union hsingle using 1
  ext ⟨x, y⟩
  cases x <;> cases y <;> simp [e, Prod.map]

/-- Finite disjoint Poisson cells satisfy the chain-height concentration bound
up to an explicit collision error. -/
theorem poisson_chain_level_bound_finite_cells
    (hTal : TalagrandProductConcentrationInput) {d : ℕ} {Ω ι : Type}
    [MeasurableSpace Ω] [Fintype ι] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → Set (Space d)} {μ : Measure (Space d)}
    (hX : IsPoissonPointProcess P X μ) (C : ι → Set (Space d))
    (hC : ∀ i, MeasurableSet (C i)) (hfin : ∀ i, μ (C i) < ∞)
    (hdisj : Pairwise (Function.onFun Disjoint C))
    (r : Space d → Space d → Prop)
    (hr : MeasurableSet {p : Space d × Space d | r p.1 p.2})
    (a b : ℕ) (ha : 0 < a) (hab : b ≤ a) :
    let δ := ∑ i, (μ (C i)).toReal ^ 2
    P.real {ω | ((X ω ∩ ⋃ i, C i).chainHeight r).toNat ≤ b} *
      P.real {ω | a ≤ ((X ω ∩ ⋃ i, C i).chainHeight r).toNat} ≤
      Real.exp (-(((a : ℝ) - b)^2) / (4 * a)) + 2 * δ + δ^2 := by
  classical
  dsimp only
  let D : Set (Space d ⊕ Unit) := Set.range Sum.inl
  let f : ι → Ω → Space d ⊕ Unit := fun i ω => singletonCellOutput (X ω ∩ C i)
  have hd : MeasurableSet D := measurableSet_range_inl
  have hdiag : MeasurableSet {p : Space d × Space d | p.1 = p.2} :=
    isClosed_eq continuous_fst continuous_snd |>.measurableSet
  have ht := talagrand_independent_trial_chain_level_bound hTal ι (Space d ⊕ Unit) Ω P f
    (fun i => poisson_measurable_singletonCellOutput hX (C i) (hC i) (hfin i))
    (poisson_iIndepFun_singletonCellOutput hX C hC hfin hdisj)
    (trialOutputRel r) D hd (measurableSet_trialOutputDiag hdiag)
    (measurableSet_trialOutputRel r hr) a b ha hab
  have hlo := (poisson_chain_event_approximated_by_trials hX C hC hfin r (fun n => n ≤ b)).1
  have hhi := (poisson_chain_event_approximated_by_trials hX C hC hfin r (fun n => a ≤ n)).1
  let δ : ℝ := ∑ i, (μ (C i)).toReal ^ 2
  let L := P.real {ω | ((X ω ∩ ⋃ i, C i).chainHeight r).toNat ≤ b}
  let H := P.real {ω | a ≤ ((X ω ∩ ⋃ i, C i).chainHeight r).toNat}
  let L' := P.real {ω | trialChainRank (trialOutputRel r) D (fun i => f i ω) ≤ b}
  let H' := P.real {ω | a ≤ trialChainRank (trialOutputRel r) D (fun i => f i ω)}
  have hδ : 0 ≤ δ := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hL : 0 ≤ L := measureReal_nonneg
  have hH : 0 ≤ H := measureReal_nonneg
  have hL' : 0 ≤ L' := measureReal_nonneg
  have hH' : 0 ≤ H' := measureReal_nonneg
  have hL1 : L' ≤ 1 := measureReal_le_one
  have hH1 : H' ≤ 1 := measureReal_le_one
  have hmul : L * H ≤ (L' + δ) * (H' + δ) :=
    mul_le_mul hlo hhi hH (add_nonneg hL' hδ)
  have hs1 := mul_nonneg hδ (sub_nonneg.mpr hL1)
  have hs2 := mul_nonneg hδ (sub_nonneg.mpr hH1)
  change L' * H' ≤ _ at ht
  change L * H ≤ _
  nlinarith

end ParetoPeeling.HigherDim
