import ParetoPeeling.Steps.Corrected.GeneralCorollariesCompatibility
import ParetoPeeling.Steps.Corrected.GeneralCorollariesIntensity
import ParetoPeeling.Steps.Corrected.GeneralCorollariesUniform
import ParetoPeeling.Proofs.Corrected.ConstantConvex

/-! # Product-density convergence under mass coordinates -/

open Set Filter MeasureTheory
namespace ParetoPeeling
open Lemma23Counterexample (ellOne)
universe u

/-- Product-density peeling converges to the constant-density envelope in
mass coordinates. -/
theorem ae_tendstoUniformlyOn_productDensity (hI : LongestChainBoxInput)
    (α β : ℝ → ℝ) (hα : Continuous α) (hβ : Continuous β)
    (hαpos : ∀ t, 0 < α t) (hβpos : ∀ t, 0 < β t)
    (hαsurj : Function.Surjective (fun t => intervalIntegral α 0 t volume))
    (hβsurj : Function.Surjective (fun t => intervalIntegral β 0 t volume))
    (D : Set Plane) (hne : D.Nonempty) (hD : IsOpen D) (hb : Bornology.IsBounded D)
    (hconv : Convex ℝ D) (c : ℝ) (hc : 0 < c)
    (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → Set Plane) :
    let T : Plane → Plane := fun x => pt (intervalIntegral α 0 (x 0) volume)
      (intervalIntegral β 0 (x 1) volume)
    (∀ n, IsPoissonPointProcess P (X n)
      (poissonIntensity (T ⁻¹' D) fun x => (n : ℝ) * (c * α (x 0) * β (x 1)))) →
    ∀ᵐ ω ∂P, TendstoUniformlyOn (fun n => rescaledHeight ellOne n (X n ω))
      (constantConvexEnvelope ellOne D c ∘ T) atTop (closure (T ⁻¹' D)) := by
  let A := massPrimitiveHomeomorph α hα hαpos hαsurj
  let B := massPrimitiveHomeomorph β hβ hβpos hβsurj
  let T := coordinateHomeomorph A B
  let U := T ⁻¹' D
  let f : Plane → ℝ := fun x => c * α (x 0) * β (x 1)
  change (∀ n, IsPoissonPointProcess P (X n)
      (poissonIntensity U fun x => (n : ℝ) * f x)) →
    ∀ᵐ ω ∂P, TendstoUniformlyOn (fun n => rescaledHeight ellOne n (X n ω))
      (constantConvexEnvelope ellOne D c ∘ T) atTop (closure U)
  intro hX
  have hUb : Bornology.IsBounded U :=
    (coordinateHomeomorph_preimage_open_bounded A B D hD hb).2
  have hf : IsAdmissibleDensity U f :=
    productDensity_admissible α β c hα hβ hαpos hβpos hc U hUb
  have hfin : ∀ᵐ ω ∂P, ∀ n, (X n ω).Finite := ae_all_iff.2 fun n =>
    ((hX n).ae_finite_inter MeasurableSet.univ (hf.poissonIntensity_lt_top hUb n univ)).mono
      fun ω hω => by rwa [inter_univ] at hω
  have hY : ∀ n, IsPoissonPointProcess P (fun ω => T '' X n ω)
      (poissonIntensity D fun _ => (n : ℝ) * c) := by
    intro n
    apply IsPoissonPointProcess.massCoordinates_image hα hβ hαpos hβpos hαsurj hβsurj
      D hD.measurableSet ((n : ℝ) * c) (mul_nonneg (Nat.cast_nonneg n) hc.le)
    convert hX n using 2 <;> ext x <;>
      simp [U, T, A, B, coordinateHomeomorph, f, mul_assoc, mul_left_comm, mul_comm]
  have hfacet : ellOne.HasBoundaryFacet :=
    PlanarNorm.hasBoundaryFacet_iff_cornerSet_nonempty.2
      ⟨Prop43Refutation.cornerUR, Prop43Refutation.cornerUR_mem⟩
  have hpe : IsParetoEfficient ellOne D := lemma41 thm21 ellOne D hD hb hconv
  have hcomp : IsCompatible ellOne D :=
    prop45 thm21 ellOne D Lemma43Printed.isPolyhedral_ellOne hb hD hpe
  have hconst : IsAdmissibleDensity D (fun _ => c) := by
    exact ⟨⟨c, by simp⟩, (by simp [hc]), continuous_const.continuousOn⟩
  have hlimit := ae_tendstoUniformlyOn_constantConvexEnvelope hI ellOne D (fun _ => c)
    hfacet hD hb hcomp hconst hne hconv c hc (by simp) Ω P (fun n ω => T '' X n ω) hY
  exact ae_coordinateHomeomorph_tendstoUniformlyOn_heights A B
    (massPrimitive_strictMono hα hαpos) (massPrimitive_strictMono hβ hβpos)
    D P X (constantConvexEnvelope ellOne D c) hfin hlimit

end ParetoPeeling
