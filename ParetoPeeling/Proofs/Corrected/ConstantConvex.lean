import ParetoPeeling.Steps.Corrected.ConstantConvexConvergence
import ParetoPeeling.Steps.Corrected.ConstantConvexUpperRelaxed
import ParetoPeeling.Steps.Sec4.Prop41
import ParetoPeeling.Steps.Sec4.Prop44
import ParetoPeeling.Proofs.Sec3.LongestChain
import ParetoPeeling.Proofs.Sec4.LInfEstimate
import ParetoPeeling.Proofs.Sec6.ConditionalSupersolution
import ParetoPeeling.Proofs.Sec7.PlanarGrowth
import ParetoPeeling.Proofs.Sec7.DualTwo
import ParetoPeeling.Proofs.Sec7.Nonzero
import ParetoPeeling.Proofs.Sec7.ReducedGrowth

/-! # Constant-density convergence on a compatible convex domain -/

open MeasureTheory Filter Set Topology

namespace ParetoPeeling

universe u

/-- Almost sure uniform convergence of the rescaled heights to the support
envelope, for any coupling of the Poisson processes. -/
theorem ae_tendstoUniformlyOn_constantConvexEnvelope (hI : LongestChainBoxInput)
    (φ : PlanarNorm) (U : Set Plane) (f : Plane → ℝ) (hφ : φ.HasBoundaryFacet)
    (hUo : IsOpen U) (hUb : Bornology.IsBounded U) (hcomp : IsCompatible φ U)
    (hf : IsAdmissibleDensity U f) (hUne : U.Nonempty) (hUconv : Convex ℝ U)
    (c : ℝ) (hc : 0 < c) (hfc : ∀ x ∈ U, f x = c)
    (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → Set Plane)
    (hX : ∀ n : ℕ, IsPoissonPointProcess P (X n)
      (poissonIntensity U fun x => (n : ℝ) * f x)) :
    ∀ᵐ ω ∂P, TendstoUniformlyOn (fun n => rescaledHeight φ n (X n ω))
      (constantConvexEnvelope φ U c) atTop (closure U) := by
  have h42 : Lemma42LInfEstimateStmt.{u} :=
    lemma42_of_prop41_prop31 (prop41 thm21) (prop31_of_input hI)
  have h44 : Prop44SupersolutionStmt.{u} :=
    prop44_of_prop61_lemmas (prop61 hI) (lemma71 (lemma62 thm21) thm21)
      (lemma72Exists lemma76) lemma73
  obtain ⟨C, -, hC⟩ := h42 φ U f hφ hUo hUb hf
  filter_upwards [hC Ω P X hX,
    ae_constant_upperHalfRelaxedLimit_le_envelope hI φ hφ U f hUo hUb hf c hc hfc Ω P X hX,
    h44 φ U f hφ hUo hUb hf Ω P X hX] with ω h1 h2 h3
  apply tendstoUniformlyOn_constantConvexEnvelope_of_relaxedBounds φ hφ hUo hUb hUne hUconv
    hcomp hf hc hfc _ h1 h2 h3
  intro n _ y
  exact mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _) (Nat.cast_nonneg _)

/-- The corrected constant-density convex-domain convergence theorem. -/
theorem thm11ConstantConvex (hI : LongestChainBoxInput) : Thm11ConstantConvexStmt.{u} := by
  intro φ U f hφ hUo hUb _ hcomp hf hUne hUconv ⟨c, hc, hfc⟩
  refine ⟨constantConvexEnvelope φ U c,
    constantConvexEnvelope_dirichlet φ hφ hUo hUb hUne hUconv hcomp hc hfc,
    fun v hv => constantConvexEnvelope_unique φ hφ hUo hUb hUne hUconv hcomp hf hc hfc hv, ?_⟩
  intro Ω _ P _ X hX
  exact ae_tendstoUniformlyOn_constantConvexEnvelope hI φ U f hφ hUo hUb hcomp hf
    hUne hUconv c hc hfc Ω P X hX

end ParetoPeeling
