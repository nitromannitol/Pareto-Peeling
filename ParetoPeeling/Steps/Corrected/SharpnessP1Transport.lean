import ParetoPeeling.Steps.Corrected.SharpnessP1Uniform
import ParetoPeeling.Steps.Corrected.SharpnessAffine

/-! # Transport of the local sharpness limit -/

open Set Filter MeasureTheory

namespace ParetoPeeling

/-- A determinant-one inverse frame transports a constant-intensity Poisson
cloud from the image domain to the normalized domain. -/
theorem sharpnessP1_poisson_inverse_frame (M : Plane ≃ₗ[ℝ] Plane)
    (hdet : LinearMap.det (M : Plane →ₗ[ℝ] Plane) = 1)
    {U : Set Plane} (hU : IsOpen U) (n : ℕ)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Set Plane)
    (hX : IsPoissonPointProcess P X (poissonIntensity (M '' U) fun _ => (n : ℝ))) :
    IsPoissonPointProcess P (fun ω => M.symm '' X ω)
      (poissonIntensity U fun _ => (n : ℝ)) := by
  have hdet' : LinearMap.det (M.symm : Plane →ₗ[ℝ] Plane) = 1 := by
    rw [LinearEquiv.det_coe_symm, hdet, inv_one]
  have ho : IsOpen (M '' U) := M.toContinuousLinearEquiv.isOpenMap _ hU
  have h := sharpness_poisson_image M.symm hdet' ho (fun _ => 1) n P X (by simpa using hX)
  have heq : M.symm '' (M '' U) = U := by
    rw [Set.image_image]
    simp only [LinearEquiv.symm_apply_apply, Set.image_id']
  simpa only [mul_one, heq] using h

/-- Uniform convergence on compact sets is transported through an invertible
linear frame, provided the clouds are eventually finite. -/
theorem sharpnessP1_transport_uniform_on_compacts (φ : PlanarNorm)
    (M : Plane ≃ₗ[ℝ] Plane) (A : ℕ → Set Plane) (V : Set Plane) (v : Plane → ℝ)
    (hfin : ∀ᶠ n : ℕ in atTop, (A n).Finite)
    (hconv : ∀ K : Set Plane, IsCompact K → K ⊆ V →
      TendstoUniformlyOn (fun n => rescaledHeight (φ.compLinearEquiv M) n (M.symm '' A n))
        v atTop K) :
    ∀ K : Set Plane, IsCompact K → K ⊆ M '' V →
      TendstoUniformlyOn (fun n => rescaledHeight φ n (A n))
        (fun x => v (M.symm x)) atTop K := by
  intro K hK hKV
  have hK' : IsCompact (M.symm '' K) := hK.image M.symm.toContinuousLinearEquiv.continuous
  have hKV' : M.symm '' K ⊆ V := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨z, hz, rfl⟩ := hKV hx
    simpa using hz
  have hc := (hconv (M.symm '' K) hK' hKV').comp M.symm
  have hKin : K ⊆ M.symm ⁻¹' (M.symm '' K) := fun x hx => ⟨x, hx, rfl⟩
  have hc' := hc.mono hKin
  apply hc'.congr
  filter_upwards [hfin] with n hn
  intro x hx
  have h := sharpness_rescaledHeight_comp_frame φ M (M.symm '' A n) (hn.image M.symm) n (M.symm x)
  have heq : M '' (M.symm '' A n) = A n := by
    rw [Set.image_image]
    simp only [LinearEquiv.apply_symm_apply, Set.image_id']
  simpa only [heq, LinearEquiv.apply_symm_apply, Function.comp_apply] using h

/-- Almost-sure compact convergence in normalized coordinates yields the
corresponding convergence for the original constant-intensity clouds. -/
theorem sharpnessP1_ae_transport_uniform (φ : PlanarNorm)
    (M : Plane ≃ₗ[ℝ] Plane) {U V : Set Plane}
    (hUb : Bornology.IsBounded U) (v : Plane → ℝ)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : ℕ → Ω → Set Plane)
    (hX : ∀ n, IsPoissonPointProcess P (X n) (poissonIntensity (M '' U) fun _ => (n : ℝ)))
    (hconv : ∀ᵐ ω ∂P, ∀ K : Set Plane, IsCompact K → K ⊆ V →
      TendstoUniformlyOn
        (fun n => rescaledHeight (φ.compLinearEquiv M) n (M.symm '' X n ω)) v atTop K) :
    ∀ᵐ ω ∂P, ∀ K : Set Plane, IsCompact K → K ⊆ M '' V →
      TendstoUniformlyOn (fun n => rescaledHeight φ n (X n ω))
        (fun x => v (M.symm x)) atTop K := by
  have hb : Bornology.IsBounded (M '' U) := M.toContinuousLinearEquiv.lipschitz.isBounded_image hUb
  have hf : IsAdmissibleDensity (M '' U) (fun _ => 1) := by
    refine ⟨⟨1, ?_⟩, ?_, continuousOn_const⟩ <;> simp
  have hfin : ∀ᵐ ω ∂P, ∀ n, (X n ω).Finite := ae_all_iff.2 fun n =>
    ((hX n).ae_finite_inter MeasurableSet.univ (by simpa only [mul_one] using hf.poissonIntensity_lt_top hb n univ)).mono
      fun ω hω => by simpa only [inter_univ] using hω
  filter_upwards [hconv, hfin] with ω hω hωfin
  exact sharpnessP1_transport_uniform_on_compacts φ M (fun n => X n ω) V v
    (Eventually.of_forall hωfin) hω

/-- A normalized almost-sure local limit transfers to every coupling of
constant-intensity Poisson clouds in the original domain. -/
theorem sharpnessP1_transport_poisson_limit (φ : PlanarNorm)
    (M : Plane ≃ₗ[ℝ] Plane)
    (hdet : LinearMap.det (M : Plane →ₗ[ℝ] Plane) = 1)
    {U V : Set Plane} (hU : IsOpen U) (hUb : Bornology.IsBounded U) (v : Plane → ℝ)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : ℕ → Ω → Set Plane)
    (hX : ∀ n, IsPoissonPointProcess P (X n) (poissonIntensity (M '' U) fun _ => (n : ℝ)))
    (hlocal : ∀ Y : ℕ → Ω → Set Plane,
      (∀ n, IsPoissonPointProcess P (Y n) (poissonIntensity U fun _ => (n : ℝ))) →
      ∀ᵐ ω ∂P, ∀ K : Set Plane, IsCompact K → K ⊆ V →
        TendstoUniformlyOn (fun n => rescaledHeight (φ.compLinearEquiv M) n (Y n ω))
          v atTop K) :
    ∀ᵐ ω ∂P, ∀ K : Set Plane, IsCompact K → K ⊆ M '' V →
      TendstoUniformlyOn (fun n => rescaledHeight φ n (X n ω))
        (fun x => v (M.symm x)) atTop K := by
  apply sharpnessP1_ae_transport_uniform φ M hUb v P X hX
  apply hlocal (fun n ω => M.symm '' X n ω)
  intro n
  exact sharpnessP1_poisson_inverse_frame M hdet hU n P (X n) (hX n)

end ParetoPeeling
