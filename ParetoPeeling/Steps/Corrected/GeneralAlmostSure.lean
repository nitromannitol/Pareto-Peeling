import ParetoPeeling.Steps.Corrected.GeneralUpperBoundary
import ParetoPeeling.Steps.Corrected.GeneralLowerCloud
import ParetoPeeling.Steps.Corrected.GeneralExposedCone
import ParetoPeeling.Proofs.Sec4.BoundaryContinuity

/-! # Almost sure least supersolution and convergence -/

open MeasureTheory Filter Set

namespace ParetoPeeling

universe u

/-- For any coupling of the Poisson clouds, almost every realization has a
least finite-witness supersolution as its lower half-relaxed limit, and the
heights converge to it uniformly on compact sets. -/
theorem ae_general_pathwise_limit
    (hI : LongestChainBoxInput) (φ : PlanarNorm) (U : Set Plane) (f : Plane → ℝ)
    (hφ : φ.HasBoundaryFacet) (hU : IsOpen U) (hUb : Bornology.IsBounded U)
    (hPE : IsParetoEfficient φ U) (hcomp : IsCompatible φ U) (hf : IsAdmissibleDensity U f)
    (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → Set Plane)
    (hX : ∀ n, IsPoissonPointProcess P (X n) (poissonIntensity U fun x => (n : ℝ) * f x)) :
    ∀ᵐ ω ∂P, let V := fun x => (lowerHalfRelaxedLimit
        (fun n => rescaledHeight φ n (X n ω)) x).toReal
      IsGeneralPeelingSupersolution φ U f V ∧
        (∀ b, IsGeneralPeelingSupersolution φ U f b → ∀ x, V x ≤ b x) ∧
        Continuous V ∧
        TendstoUniformlyOn (fun n => rescaledHeight φ n (X n ω)) V atTop (closure U) := by
  obtain ⟨C, _, hC⟩ := lemma42_of_prop41_prop31 (prop41 thm21) (prop31_of_input hI)
    φ U f hφ hU hUb hf
  obtain ⟨A, _, hA⟩ := lemma43Corrected_of_prop41_prop31 (prop41 thm21) (prop31_of_input hI)
    φ U hUb hU hPE hcomp
  have hsub : ∀ᵐ ω ∂P, ∀ n, X n ω ⊆ U := ae_all_iff.2 fun n =>
    ((hX n).ae_inter_eq_empty_of_measure_eq_zero hU.measurableSet.compl (by
      rw [poissonIntensity_apply _ _ hU.measurableSet.compl, compl_inter_self]; simp)).mono
      fun ω hω => by rwa [← Set.sdiff_eq, sdiff_eq_empty] at hω
  have hfin : ∀ᵐ ω ∂P, ∀ n, (X n ω).Finite := ae_all_iff.2 fun n =>
    ((hX n).ae_finite_inter MeasurableSet.univ (hf.poissonIntensity_lt_top hUb n univ)).mono
      fun ω hω => by rwa [inter_univ] at hω
  filter_upwards [hC Ω P X hX, hA f hf Ω P X hX, hsub, hfin,
    ae_lowerHalfRelaxedLimit_isGeneralPeelingSupersolution hI φ U f hφ hU hUb hPE hf Ω P X hX,
    ae_exposedCone_upper_inequality hI φ U f hU hUb hf Ω P X hX] with ω hc hbd hs hfin hmem hex
  let v : ℕ → Plane → ℝ := fun n => rescaledHeight φ n (X n ω)
  have hnonneg : ∀ n, 1 ≤ n → ∀ x, 0 ≤ v n x :=
    fun n _ x => rescaledHeight_nonneg φ n (X n ω) x
  have hzero : ∀ n x, x ∉ U → v n x = 0 := by
    intro n x hx
    have h := prop42 φ U hUb hU hPE (X n ω) (hfin n) ((hs n).trans subset_closure) x hx
    simp [v, rescaledHeight, heightReal, h]
  have hupperzero := upperHalfRelaxedLimit_eq_zero_of_exterior hnonneg hzero
    (fun x hx => (hbd.2 x hx).1)
  have h := general_pathwise_limit hU hUb hf.2.2 hf.2.1 hnonneg
    (upperHalfRelaxedLimit_le_of_limsup_le hc) hupperzero hmem hex
  exact ⟨hmem, h.1, h.2.1, h.2.2 (closure U) hUb.isCompact_closure⟩

end ParetoPeeling
