import ParetoPeeling.Proofs.Sec3.NDSConsistency
import ParetoPeeling.Proofs.Sec6.ConditionalSupersolution

/-! # A simultaneous simplex-chain event

The countably many corner directions, all indices, and all simplex queries are handled on
one event. Complete convergence makes no assumption on the coupling across indices.
-/

open MeasureTheory Filter Set Topology
open scoped ENNReal Pointwise

namespace ParetoPeeling

universe u

/-- Simultaneous finiteness, support and simplex-chain upper bounds in every corner frame. -/
theorem onePair_simplex_chain_event (hI : LongestChainBoxInput)
    (φ : PlanarNorm) (U : Set Plane) (f : Plane → ℝ) (hU : IsOpen U)
    (hUb : Bornology.IsBounded U) (hf : IsAdmissibleDensity U f)
    (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → Set Plane)
    (hX : ∀ n, IsPoissonPointProcess P (X n) (poissonIntensity U fun x => (n : ℝ) * f x)) :
    ∃ g : Plane → Plane → ℝ,
      (∀ p ∈ φ.cornerSet, ∀ z : Plane,
        z 0 • φ.flatW p + z 1 • φ.flatV p ∈ U →
          g p z = cross (φ.flatW p) (φ.flatV p) * f (z 0 • φ.flatW p + z 1 • φ.flatV p)) ∧
      ∀ᵐ ω ∂P, (∀ n, (X n ω).Finite) ∧ (∀ n, X n ω ⊆ U) ∧
        ∀ p ∈ φ.cornerSet, ∀ v : Plane, 0 < v 0 → 0 < v 1 → ∀ x : Plane,
          limsup (fun n : ℕ =>
            (longestChain ((x +ᵥ ndsSimplex v) ∩ qLinearMap (φ.flatW p) (φ.flatV p) '' X n ω) : ℝ≥0∞) /
              (n : ℝ≥0∞) ^ (1 / 2 : ℝ)) atTop ≤
            ((⨆ y ∈ x +ᵥ ndsSimplex v, ENNReal.ofReal (g p y)) / ENNReal.ofReal (v 0 * v 1)) ^
              (1 / 2 : ℝ) := by
  choose! g hg0 hgM hgloc hgval hgmap using fun p (hp : p ∈ φ.cornerSet) =>
    prop61ImageIntensityStep_holds φ p hp U f hU hf
  have hY : ∀ p ∈ φ.cornerSet, ∀ n : ℕ, IsPoissonPointProcess P
      (fun ω => qLinearMap (φ.flatW p) (φ.flatV p) '' X n ω)
      (poissonIntensity Set.univ fun z => (n : ℝ) * g p z) := fun p hp n => by
    rw [← hgmap p hp n]
    exact (hX n).image (lemma42LinearBijectionStep_holds φ p hp).1 (lemma42LinearBijectionStep_holds φ p hp).2
  have h32 := (ae_ball_iff φ.countable_cornerSet).2 fun p hp =>
    prop32 hI (g p) (hg0 p hp) (hgloc p hp) Ω P
      (fun n ω => qLinearMap (φ.flatW p) (φ.flatV p) '' X n ω) (hY p hp)
  have hsub : ∀ᵐ ω ∂P, ∀ n, X n ω ⊆ U := ae_all_iff.2 fun n =>
    ((hX n).ae_inter_eq_empty_of_measure_eq_zero hU.measurableSet.compl (by
      rw [poissonIntensity_apply _ _ hU.measurableSet.compl, compl_inter_self]; simp)).mono
      fun ω hω => by rwa [← sdiff_eq, sdiff_eq_empty] at hω
  have hfin : ∀ᵐ ω ∂P, ∀ n, (X n ω).Finite := ae_all_iff.2 fun n =>
    ((hX n).ae_finite_inter MeasurableSet.univ (hf.poissonIntensity_lt_top hUb n univ)).mono
      fun ω hω => by rwa [inter_univ] at hω
  refine ⟨g, hgval, ?_⟩
  filter_upwards [h32, hsub, hfin] with ω h32ω hsubω hfinω
  exact ⟨hfinω, hsubω, h32ω⟩

end ParetoPeeling
