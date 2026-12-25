import ParetoPeeling.Steps.Corrected.GeneralLowerMember
import ParetoPeeling.Steps.Sec4.Prop42
import ParetoPeeling.Steps.Sec4.Prop41
import ParetoPeeling.Proofs.Sec4.LInfEstimate
import ParetoPeeling.Steps.Sec4.Prop44
import ParetoPeeling.Proofs.Sec6.ConditionalSupersolution
import ParetoPeeling.Proofs.Sec7.PlanarGrowth
import ParetoPeeling.Proofs.Sec7.DualTwo
import ParetoPeeling.Proofs.Sec7.Nonzero
import ParetoPeeling.Proofs.Sec7.ReducedGrowth

/-! # Almost sure lower relaxed-limit membership -/

open MeasureTheory Filter Set

namespace ParetoPeeling

universe u

/-- Under the standing hypotheses, the lower half-relaxed limit of the
rescaled finite-cloud heights belongs almost surely to the finite-witness
supersolution class. -/
theorem ae_lowerHalfRelaxedLimit_isGeneralPeelingSupersolution
    (hI : LongestChainBoxInput) (φ : PlanarNorm) (U : Set Plane) (f : Plane → ℝ)
    (hφ : φ.HasBoundaryFacet) (hUo : IsOpen U) (hUb : Bornology.IsBounded U)
    (hPE : IsParetoEfficient φ U) (hf : IsAdmissibleDensity U f)
    (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → Set Plane)
    (hX : ∀ n, IsPoissonPointProcess P (X n) (poissonIntensity U fun x => (n : ℝ) * f x)) :
    ∀ᵐ ω ∂P, IsGeneralPeelingSupersolution φ U f
      (fun x => (lowerHalfRelaxedLimit (fun n => rescaledHeight φ n (X n ω)) x).toReal) := by
  obtain ⟨C, _, hC⟩ := lemma42_of_prop41_prop31 (prop41 thm21) (prop31_of_input hI)
    φ U f hφ hUo hUb hf
  have hsub : ∀ᵐ ω ∂P, ∀ n, X n ω ⊆ U := ae_all_iff.2 fun n =>
    ((hX n).ae_inter_eq_empty_of_measure_eq_zero hUo.measurableSet.compl (by
      rw [poissonIntensity_apply _ _ hUo.measurableSet.compl, compl_inter_self]; simp)).mono
      fun ω hω => by rwa [← Set.sdiff_eq, sdiff_eq_empty] at hω
  have hfin : ∀ᵐ ω ∂P, ∀ n, (X n ω).Finite := ae_all_iff.2 fun n =>
    ((hX n).ae_finite_inter MeasurableSet.univ (hf.poissonIntensity_lt_top hUb n univ)).mono
      fun ω hω => by rwa [inter_univ] at hω
  filter_upwards [hsub, hfin, hC Ω P X hX,
    prop44_of_prop61_lemmas (prop61 hI) (lemma71 (lemma62 thm21) thm21)
      (lemma72Exists lemma76) lemma73 φ U f hφ hUo hUb hf Ω P X hX] with ω hs hfin hc hsuper
  let v : ℕ → Plane → ℝ := fun n => rescaledHeight φ n (X n ω)
  have hnonneg : ∀ n, 1 ≤ n → ∀ x, 0 ≤ v n x := fun n _ x => rescaledHeight_nonneg φ n (X n ω) x
  have hzero : ∀ x ∉ U, lowerHalfRelaxedLimit v x = 0 := by
    intro x hx
    have hzero' : ∀ n, v n x = 0 := by
      intro n
      have h := prop42 φ U hUb hUo hPE (X n ω) (hfin n) ((hs n).trans subset_closure) x hx
      simp [v, rescaledHeight, heightReal, h]
    apply le_antisymm
    · rw [lowerHalfRelaxedLimit_eq_iSup_relaxedInf]
      refine iSup₂_le fun δ hδ => ?_
      obtain ⟨n, hn, hinv⟩ := (eventually_one_le_and_inv_le hδ).exists
      have hb := relaxedInf_le_coe (u := v) hn (x := x) (y := x) (δ := δ) (by simpa using hinv)
      simpa [hzero' n] using hb
    · exact le_lowerHalfRelaxedLimit_of_le (fun n hn y => EReal.coe_nonneg.mpr (hnonneg n hn y)) x
  apply lowerHalfRelaxedLimit_isGeneralPeelingSupersolution φ U f v C hnonneg
    (upperHalfRelaxedLimit_le_of_limsup_le hc) hzero hsuper
  exact Filter.Eventually.of_forall fun n => rescaledHeight_hasFiniteWitnessProperty φ (hfin n) n

end ParetoPeeling
