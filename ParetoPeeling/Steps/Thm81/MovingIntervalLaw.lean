import ParetoPeeling.Steps.Thm81.OpenLaw
import ParetoPeeling.Steps.Thm81.PoissonRestrict
import ParetoPeeling.Steps.Thm81.ProjectionInjectivity
import ParetoPeeling.Steps.Thm81.ProjectionCovers
import ParetoPeeling.Steps.Thm81.FacetTies

/-! # Chain laws inside a region of constant intensity

For a Poisson cloud of intensity `n U` and a bounded measurable `B ⊆ U`, the restriction `X ∩ B`
is a Poisson cloud of intensity `n` on `B` (`poisson_process_restrict_domain`). The longest
signed-cone chain of `X ∩ B` therefore has the same law as that of a homogeneous cloud of
intensity `n` restricted to `B`. This is the law identity used to transfer almost-sure chain
bounds from homogeneous clouds to clouds of intensity `n U`,
without any extension construction. -/

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal

namespace ParetoPeeling.HigherDim

/-- The intensity `n` on a bounded measurable set has finite total mass there. -/
theorem poissonIntensity_lt_top_of_bounded {d : ℕ} {B : Set (Space d)} (n : ℕ)
    (hB : MeasurableSet B) (hbd : Bornology.IsBounded B) :
    poissonIntensity B n B < ⊤ := by
  unfold poissonIntensity
  rw [withDensity_const, Measure.smul_apply, Measure.restrict_apply hB, Set.inter_self,
    smul_eq_mul]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hbd.measure_lt_top

/-- Fibers of coordinate sums and differences are null for `poissonIntensity B n`. -/
theorem poissonIntensity_fiber_null {d : ℕ} (B : Set (Space d)) (n : ℕ) (j k : Fin d)
    (hjk : j ≠ k) (a : ℝ) :
    poissonIntensity B n {x : Space d | x j - x k = a} = 0 ∧
      poissonIntensity B n {x : Space d | x j + x k = a} = 0 := by
  have hmeas (f : Space d → ℝ) (hf : Continuous f) :
      MeasurableSet {x : Space d | f x = a} :=
    measurableSet_eq_fun hf.measurable measurable_const
  have hnull {S : Set (Space d)} (hS : MeasurableSet S) (hv : volume S = 0) :
      poissonIntensity B n S = 0 := by
    unfold poissonIntensity
    rw [withDensity_const, Measure.smul_apply, Measure.restrict_apply hS,
      measure_mono_null inter_subset_left hv, smul_zero]
  obtain ⟨h1, h2⟩ := volume_coordinate_sum_diff_fiber j k hjk a
  exact ⟨hnull (hmeas (fun x => x j - x k) (by fun_prop)) h1,
    hnull (hmeas (fun x => x j + x k) (by fun_prop)) h2⟩

/-- Almost surely, a Poisson cloud of intensity `poissonIntensity B n` has no signed-cone facet
ties among its points in `B`. -/
theorem ae_no_facet_ties_of_poissonIntensity {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : Ω → Set (Space d)} {n : ℕ}
    {B : Set (Space d)} (hZ : IsPoissonPointProcess P Z (poissonIntensity B n))
    (hB : MeasurableSet B) (hbd : Bornology.IsBounded B) (k : Fin d) (s : Bool) :
    ∀ᵐ ω ∂P, ∀ x ∈ Z ω ∩ B, ∀ y ∈ Z ω ∩ B, x ≠ y → ConeLE (linfCone k s) x y →
      y - x ∈ interior (linfCone k s) := by
  have hcompact : IsCompact (closure B) := hbd.isCompact_closure
  have hfin : poissonIntensity B n B < ⊤ := poissonIntensity_lt_top_of_bounded n hB hbd
  have hall : ∀ᵐ ω ∂P, ∀ j : Fin d, j ≠ k →
      Set.InjOn (fun x : Space d => x j - x k) (Z ω ∩ B) ∧
      Set.InjOn (fun x : Space d => x j + x k) (Z ω ∩ B) := by
    rw [ae_all_iff]
    intro j
    by_cases hj : j = k
    · exact Filter.Eventually.of_forall (by intro ω h; exact False.elim (h hj))
    · have hd : ∀ᵐ ω ∂P, Set.InjOn (fun x : Space d => x j - x k) (Z ω ∩ B) := by
        let f : Space d → ℝ := fun x => x j - x k
        have hf : Continuous f := by fun_prop
        apply poisson_ae_projection_injective_of_null_fibers hZ B hB hfin f hf.measurable
          (f '' closure B) (hcompact.image hf)
        · intro x hx
          exact ⟨x, subset_closure hx, rfl⟩
        · intro a
          exact (poissonIntensity_fiber_null B n j k hj a).1
      have hs : ∀ᵐ ω ∂P, Set.InjOn (fun x : Space d => x j + x k) (Z ω ∩ B) := by
        let f : Space d → ℝ := fun x => x j + x k
        have hf : Continuous f := by fun_prop
        apply poisson_ae_projection_injective_of_null_fibers hZ B hB hfin f hf.measurable
          (f '' closure B) (hcompact.image hf)
        · intro x hx
          exact ⟨x, subset_closure hx, rfl⟩
        · intro a
          exact (poissonIntensity_fiber_null B n j k hj a).2
      filter_upwards [hd, hs] with ω h1 h2 _
      exact ⟨h1, h2⟩
  filter_upwards [hall] with ω hω
  exact no_cone_facet_ties_of_projection_injective k s (Z ω ∩ B)
    (fun j hj => (hω j hj).1) (fun j hj => (hω j hj).2)

/-- **Chain law inside a region of constant intensity.** For a Poisson cloud `X` of intensity
`n U` and a homogeneous Poisson cloud `Y` of intensity `n` on the whole space, and a bounded
measurable `B ⊆ U`, the longest signed-cone chain of the restrictions to `B` has the same law. -/
theorem poisson_chain_law_eq_of_subset {d : ℕ} {Ω Ω' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P]
    [IsProbabilityMeasure P'] {U : Set (Space d)} {n : ℕ} {X : Ω → Set (Space d)}
    {Y : Ω' → Set (Space d)}
    (hX : IsPoissonPointProcess P X (poissonIntensity U n))
    (hY : IsPoissonPointProcess P' Y (poissonIntensity (Set.univ : Set (Space d)) n))
    {B : Set (Space d)} (hB : MeasurableSet B) (hbd : Bornology.IsBounded B) (hBU : B ⊆ U)
    (k : Fin d) (s : Bool) :
    P.map (fun ω => (coneLongestChain (linfCone k s) (X ω ∩ B)).toNat) =
      P'.map (fun ω => (coneLongestChain (linfCone k s) (Y ω ∩ B)).toNat) := by
  have hX' := poisson_process_restrict_domain hX hB hBU
  have hY' := poisson_process_restrict_domain hY hB (Set.subset_univ B)
  have hfin : poissonIntensity B n B < ⊤ := poissonIntensity_lt_top_of_bounded n hB hbd
  have hties := ae_no_facet_ties_of_poissonIntensity hX' hB hbd k s
  have hties' := ae_no_facet_ties_of_poissonIntensity hY' hB hbd k s
  have key := poisson_linf_chain_law_eq_of_ae_no_facet_ties hX' hY' B hB hfin k s hties hties'
  simpa only [Set.inter_assoc, Set.inter_self] using key

end ParetoPeeling.HigherDim
