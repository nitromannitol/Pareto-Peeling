import ParetoPeeling.Proofs.Corrected.SharpnessP1TheoremL
import ParetoPeeling.Proofs.Corrected.SharpnessEquivalence

/-! # The norm classification from constant-density sharpness -/

open Set Filter MeasureTheory
open scoped Topology

namespace ParetoPeeling

universe u

/-- The equivalence in Theorem K follows already from the constant-density
counterexample in Theorem L. -/
theorem sharpnessP1_K_equivalence (hI : LongestChainBoxInput)
    (φ : PlanarNorm) (hφ : φ.HasBoundaryFacet) :
    (∃ p ∈ φ.cornerSet, φ.cornerSet = {p, -p}) ↔
      ∀ U f, IsOpen U → Bornology.IsBounded U → IsParetoEfficient φ U →
        IsCompatible φ U → IsAdmissibleDensity U f → SharpnessConvergenceConclusion.{u} φ U f := by
  constructor
  · exact sharpnessK_of_one_pair hI φ hφ
  · intro hall
    apply (sharpness_one_pair_iff_not_two φ hφ).2
    intro htwo
    obtain ⟨U, M, R, hR, hdet, hU, hb, hconn, hnconv, he, hc, hball, hnot,
      ⟨ψ, hψ, htouch, hstrict⟩, hlocal⟩ := thm11SharpnessL.{u} hI φ htwo
    have hf : IsAdmissibleDensity U (fun _ => 1) := by
      refine ⟨⟨1, ?_⟩, ?_, continuousOn_const⟩ <;> simp
    obtain ⟨ū, hsol, -, hconv⟩ := hall U (fun _ => 1) hU hb he hc hf
    obtain ⟨Ω, _, P, _, X, hX⟩ := thm11PoissonRealizationStep.{u} U (fun _ => 1) hU hb hf
    haveI : (ae P).NeBot := ae_neBot.2 (IsProbabilityMeasure.ne_zero P)
    have hX' : ∀ n, IsPoissonPointProcess P (X n) (poissonIntensity U fun _ => (n : ℝ)) := by
      simpa only [mul_one] using hX
    obtain ⟨ω, hω, hωlocal⟩ := ((hconv Ω P X hX).and (hlocal Ω P X hX')).exists
    let B := M '' Metric.ball (0 : Plane) (1 / 4 : ℝ)
    have hBopen : IsOpen B := M.toContinuousLinearEquiv.isOpenMap _ Metric.isOpen_ball
    have hB0 : (0 : Plane) ∈ B := by
      refine ⟨0, ?_, map_zero M⟩
      simp
    have hEq : ∀ x ∈ B, ū x = sharpnessLocalProfile R (M.symm x) := by
      intro x hx
      have hxU : x ∈ U := hball hx
      have ht1 := hω.tendsto_at (subset_closure hxU)
      have ht2 := (hωlocal {x} isCompact_singleton (singleton_subset_iff.2 hx)).tendsto_at (mem_singleton x)
      exact tendsto_nhds_unique ht1 ht2
    obtain ⟨r, hr, hbound, hvalue⟩ := htouch
    obtain ⟨s, hs, hsB⟩ := Metric.isOpen_iff.1 hBopen 0 hB0
    have htest : TouchesFromAbove ψ ū 0 := by
      refine ⟨min r (s / 2), lt_min hr (half_pos hs), ?_, ?_⟩
      · intro y hy
        have hyr : y ∈ Metric.closedBall 0 r :=
          Metric.closedBall_subset_closedBall (min_le_left _ _) hy
        have hyB : y ∈ B := hsB (by
          rw [Metric.mem_ball]
          have hy' := Metric.mem_closedBall.1 hy
          exact lt_of_le_of_lt hy' (lt_of_le_of_lt (min_le_right _ _) (half_lt_self hs)))
        rw [hEq y hyB]
        exact hbound y hyr
      · rw [hEq 0 hB0]
        exact hvalue
    exact (not_lt_of_ge (hsol.2.1.2.1.2 0 (hball hB0) ψ hψ htest)) hstrict

end ParetoPeeling
