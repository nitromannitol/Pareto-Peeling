import ParetoPeeling.Proofs.Sec3.NDSConsistency
import ParetoPeeling.Proofs.Sec6.ConditionalSupersolution

/-! # Simultaneous simplex estimates in flat-cone coordinates -/

open MeasureTheory Filter Set
open scoped ENNReal Pointwise

namespace ParetoPeeling

universe u

/-- For every flat cone simultaneously, the transformed Poisson clouds satisfy
the simplex longest-chain upper estimate at every vertex and for every positive
pair of simplex parameters. The transformed density includes the positive
Jacobian `cross (flatW p) (flatV p)` on the image of `U`. -/
theorem ae_flatCone_simplex_chain_bounds (hI : LongestChainBoxInput)
    (φ : PlanarNorm) (U : Set Plane) (f : Plane → ℝ) (hU : IsOpen U)
    (hf : IsAdmissibleDensity U f) (Ω : Type u) [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → Set Plane)
    (hX : ∀ n, IsPoissonPointProcess P (X n)
      (poissonIntensity U fun x => (n : ℝ) * f x)) :
    ∃ g : Plane → Plane → ℝ,
      (∀ p ∈ φ.cornerSet, ∀ z : Plane,
        z 0 • φ.flatW p + z 1 • φ.flatV p ∈ U →
          g p z = cross (φ.flatW p) (φ.flatV p) * f (z 0 • φ.flatW p + z 1 • φ.flatV p)) ∧
      ∀ᵐ ω ∂P, ∀ p ∈ φ.cornerSet, ∀ v : Plane, 0 < v 0 → 0 < v 1 → ∀ x : Plane,
        limsup (fun n : ℕ =>
          (longestChain ((x +ᵥ ndsSimplex v) ∩
            (qLinearMap (φ.flatW p) (φ.flatV p) '' X n ω)) : ℝ≥0∞) /
              (n : ℝ≥0∞) ^ (1 / 2 : ℝ)) atTop ≤
          ((⨆ y ∈ x +ᵥ ndsSimplex v, ENNReal.ofReal (g p y)) /
            ENNReal.ofReal (v 0 * v 1)) ^ (1 / 2 : ℝ) := by
  choose! g hg0 hgM hgloc hgval hgmap using fun p (hp : p ∈ φ.cornerSet) =>
    prop61ImageIntensityStep_holds φ p hp U f hU hf
  have hY : ∀ p ∈ φ.cornerSet, ∀ n : ℕ, IsPoissonPointProcess P
      (fun ω => qLinearMap (φ.flatW p) (φ.flatV p) '' X n ω)
      (poissonIntensity Set.univ fun z => (n : ℝ) * g p z) := fun p hp n => by
    rw [← hgmap p hp n]
    exact (hX n).image (lemma42LinearBijectionStep_holds φ p hp).1
      (lemma42LinearBijectionStep_holds φ p hp).2
  refine ⟨g, hgval, ?_⟩
  exact (ae_ball_iff φ.countable_cornerSet).2 fun p hp =>
    prop32 hI (g p) (hg0 p hp) (hgloc p hp) Ω P
      (fun n ω => qLinearMap (φ.flatW p) (φ.flatV p) '' X n ω) (hY p hp)

end ParetoPeeling
