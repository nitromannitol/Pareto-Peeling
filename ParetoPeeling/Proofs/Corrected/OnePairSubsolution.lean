import ParetoPeeling.Proofs.Corrected.OnePairSlope
import ParetoPeeling.Steps.Corrected.OnePairChainEvent

/-! # Subsolution for one opposite pair of facets -/

open MeasureTheory Filter Set Topology
open scoped ENNReal Pointwise InnerProductSpace

namespace ParetoPeeling

universe u

/-- The upper half-relaxed limit is a viscosity subsolution when the corner set
consists of one opposite pair. The Poisson processes may have any coupling. -/
theorem onePair_subsolution (hI : LongestChainBoxInput)
    (φ : PlanarNorm) (U : Set Plane) (f : Plane → ℝ) (p : Plane)
    (hp : p ∈ φ.cornerSet) (hpair : φ.cornerSet = {p, -p})
    (hU : IsOpen U) (hUb : Bornology.IsBounded U) (hf : IsAdmissibleDensity U f)
    (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → Set Plane)
    (hX : ∀ n, IsPoissonPointProcess P (X n) (poissonIntensity U fun x => (n : ℝ) * f x)) :
    ∀ᵐ ω ∂P, IsViscositySubsolutionEReal φ.effHamiltonian f U
      (upperHalfRelaxedLimit fun n => rescaledHeight φ n (X n ω)) := by
  obtain ⟨g, hgval, hevent⟩ := onePair_simplex_chain_event hI φ U f hU hUb hf Ω P X hX
  filter_upwards [hevent] with ω hω
  refine ⟨(upperSemicontinuous_upperHalfRelaxedLimit _).upperSemicontinuousOn _, ?_⟩
  intro x₀ hx₀ ψ hψ htouch
  have hcore : ∀ q ∈ φ.cornerSet, 0 < ⟪gradient ψ x₀, φ.flatV q⟫_ℝ →
      0 < ⟪gradient ψ x₀, φ.flatW q⟫_ℝ →
      ⟪gradient ψ x₀, φ.flatV q⟫_ℝ * ⟪gradient ψ x₀, φ.flatW q⟫_ℝ ≤
        cross (φ.flatW q) (φ.flatV q) * f x₀ := by
    intro q hq hα hβ
    have hqpair : φ.cornerSet = {q, -q} := by
      have hq' := hq
      rw [hpair] at hq'
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq'
      rcases hq' with rfl | rfl
      · exact hpair
      · rw [hpair]
        ext z
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, neg_neg]
        exact or_comm
    exact onePair_mul_le_cross_mul hq hqpair hU hf hω.1 (hgval q hq) (hω.2.2 q hq)
      hx₀ hψ.differentiableAt htouch hα hβ
  have hf0 := hf.2.1 x₀ hx₀
  refine Prop43Conditional.effHamiltonian_le_of_forall hf0.le fun q hq => ?_
  have hc := ConeReduction.cross_flatW_flatV_pos hq
  have hcr : |cross (φ.flatV q) (φ.flatW q)| = cross (φ.flatW q) (φ.flatV q) := by
    rw [show cross (φ.flatV q) (φ.flatW q) = -cross (φ.flatW q) (φ.flatV q) by unfold cross; ring,
      abs_neg, abs_of_pos hc]
  rw [hcr, div_le_iff₀ hc]
  rcases le_or_gt (⟪gradient ψ x₀, φ.flatV q⟫_ℝ * ⟪gradient ψ x₀, φ.flatW q⟫_ℝ) 0 with h0 | h0
  · have := mul_pos hf0 hc
    linarith
  · rcases pos_and_pos_or_neg_and_neg_of_mul_pos h0 with ⟨hα, hβ⟩ | ⟨hα, hβ⟩
    · have := hcore q hq hα hβ
      linarith
    · have hnq := PlanarNorm.neg_mem_cornerSet_iff.2 hq
      obtain ⟨hwn, hvn⟩ := PlanarNorm.flatW_neg_and_flatV_neg (φ := φ) q
      have h1 := hcore (-q) hnq (by rw [hvn, inner_neg_right]; linarith)
        (by rw [hwn, inner_neg_right]; linarith)
      rw [hvn, hwn, inner_neg_right, inner_neg_right, neg_mul_neg,
        show cross (-φ.flatW q) (-φ.flatV q) = cross (φ.flatW q) (φ.flatV q) by simp [cross]] at h1
      linarith

end ParetoPeeling
