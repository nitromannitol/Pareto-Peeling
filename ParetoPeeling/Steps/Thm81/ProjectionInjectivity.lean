import ParetoPeeling.Steps.Thm81.SmallMassPartition
import ParetoPeeling.Steps.Thm81.FacetTies

/-! General position of a Poisson cloud under a null-fiber projection. -/

open Set MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

namespace ParetoPeeling.HigherDim

/-- A projection with null fibers is almost surely injective on the part of a
Poisson cloud in a finite-intensity measurable set with compact projected range. -/
theorem poisson_ae_projection_injective_of_null_fibers {d : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → Set (Space d)} {μ : Measure (Space d)}
    (hX : IsPoissonPointProcess P X μ) (B : Set (Space d)) (hB : MeasurableSet B)
    (hBfin : μ B < ∞) (f : Space d → ℝ) (hf : Measurable f)
    (K : Set ℝ) (hK : IsCompact K) (hBK : ∀ x ∈ B, f x ∈ K)
    (hzero : ∀ a, μ (f ⁻¹' {a}) = 0) :
    ∀ᵐ ω ∂P, Set.InjOn f (X ω ∩ B) := by
  classical
  letI : IsFiniteMeasure (μ.restrict B) := isFiniteMeasure_restrict.mpr hBfin.ne
  let ε : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hεpos (n : ℕ) : 0 < ε n := by simp [ε]; positivity
  have hε : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hcover (n : ℕ) := projection_disjoint_small_mass_cover μ B hB f hf K hK hBK hzero
    (ENNReal.ofReal (ε n)) (ENNReal.ofReal_pos.mpr (hεpos n))
  choose m C hC hsub hdisj hpair hmass using hcover
  apply poisson_ae_projection_injective_of_disjoint_covers hX B hBfin f m C hC hsub hdisj hpair ε hε
  · exact fun n => (hεpos n).le
  · intro n i
    exact ENNReal.toReal_le_of_le_ofReal (hεpos n).le (hmass n i).le

/-- Coordinate sum and difference projections are simultaneously injective
on a bounded portion of a homogeneous Poisson cloud. -/
theorem poisson_volume_ae_projection_injective {d : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → Set (Space d)} (hX : IsPoissonPointProcess P X volume)
    (B : Set (Space d)) (hB : MeasurableSet B) (hbounded : Bornology.IsBounded B)
    (k : Fin d) :
    ∀ᵐ ω ∂P, ∀ j : Fin d, j ≠ k →
      Set.InjOn (fun x : Space d => x j - x k) (X ω ∩ B) ∧
      Set.InjOn (fun x : Space d => x j + x k) (X ω ∩ B) := by
  have hcompact : IsCompact (closure B) := hbounded.isCompact_closure
  have hfin : volume B < ∞ := lt_of_le_of_lt (measure_mono subset_closure) hcompact.measure_lt_top
  have hd (j : Fin d) (hj : j ≠ k) :
      ∀ᵐ ω ∂P, Set.InjOn (fun x : Space d => x j - x k) (X ω ∩ B) := by
    let f : Space d → ℝ := fun x => x j - x k
    have hf : Continuous f := by fun_prop
    apply poisson_ae_projection_injective_of_null_fibers hX B hB hfin f hf.measurable
      (f '' closure B) (hcompact.image hf)
    · intro x hx
      exact ⟨x, subset_closure hx, rfl⟩
    · intro a
      exact (volume_coordinate_sum_diff_fiber j k hj a).1
  have hs (j : Fin d) (hj : j ≠ k) :
      ∀ᵐ ω ∂P, Set.InjOn (fun x : Space d => x j + x k) (X ω ∩ B) := by
    let f : Space d → ℝ := fun x => x j + x k
    have hf : Continuous f := by fun_prop
    apply poisson_ae_projection_injective_of_null_fibers hX B hB hfin f hf.measurable
      (f '' closure B) (hcompact.image hf)
    · intro x hx
      exact ⟨x, subset_closure hx, rfl⟩
    · intro a
      exact (volume_coordinate_sum_diff_fiber j k hj a).2
  have hall : ∀ᵐ ω ∂P, ∀ j : Fin d, j ≠ k →
      Set.InjOn (fun x : Space d => x j - x k) (X ω ∩ B) ∧
      Set.InjOn (fun x : Space d => x j + x k) (X ω ∩ B) := by
    rw [ae_all_iff]
    intro j
    by_cases hj : j = k
    · exact Filter.Eventually.of_forall (by intro ω h; exact False.elim (h hj))
    · filter_upwards [hd j hj, hs j hj] with ω h1 h2 h
      exact ⟨h1, h2⟩
  exact hall


/-- A homogeneous Poisson cloud almost surely has no signed-cone facet ties
in a bounded measurable region. -/
theorem poisson_volume_ae_no_facet_ties {d : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → Set (Space d)} (hX : IsPoissonPointProcess P X volume)
    (B : Set (Space d)) (hB : MeasurableSet B) (hbounded : Bornology.IsBounded B)
    (k : Fin d) (s : Bool) :
    ∀ᵐ ω ∂P, ∀ x ∈ X ω ∩ B, ∀ y ∈ X ω ∩ B,
      x ≠ y → ConeLE (linfCone k s) x y → y - x ∈ interior (linfCone k s) := by
  filter_upwards [poisson_volume_ae_projection_injective hX B hB hbounded k] with ω hω
  exact no_cone_facet_ties_of_projection_injective k s (X ω ∩ B)
    (fun j hj => (hω j hj).1) (fun j hj => (hω j hj).2)

/-- The longest signed-cone chain in a bounded measurable region is integrable. -/
theorem poisson_volume_linf_chain_integrable {d : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → Set (Space d)} (hX : IsPoissonPointProcess P X volume)
    (B : Set (Space d)) (hB : MeasurableSet B) (hbounded : Bornology.IsBounded B)
    (k : Fin d) (s : Bool) :
    Integrable (fun ω => ((coneLongestChain (linfCone k s) (X ω ∩ B)).toNat : ℝ)) P := by
  apply poisson_linf_chain_integrable_of_ae_no_facet_ties hX B hB hbounded.measure_lt_top k s
  exact poisson_volume_ae_no_facet_ties hX B hB hbounded k s

end ParetoPeeling.HigherDim
