import ParetoPeeling.Steps.Thm81.ExpectedConeShape
import ParetoPeeling.Steps.Thm81.ConeInterior
import ParetoPeeling.Steps.Thm81.ProjectionCovers

/-! Vanishing of the expected cone-chain shape on the cone boundary. -/

open Set MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

namespace ParetoPeeling.HigherDim

/-- A cone interval ending on a facet is contained in that facet. -/
theorem coneInterval_linf_facet_subset {d : ℕ} (k : Fin d) (s : Bool)
    (q : Space d) (j : Fin d) (heq : q j = q k ∨ q j = -q k) :
    coneInterval (linfCone k s) q ⊆
      (if q j = q k then {x : Space d | x j - x k = 0}
       else {x : Space d | x j + x k = 0}) := by
  intro x hx
  have hxj := abs_coordinate_le_linfNorm x j
  have hyj := abs_coordinate_le_linfNorm (q - x) j
  have hxk := abs_coordinate_le_linfNorm x k
  have hyk := abs_coordinate_le_linfNorm (q - x) k
  have hxcone := hx.1
  have hycone := hx.2
  change (if s then x k else -x k) = linfNorm x at hxcone
  change (if s then (q - x) k else -(q - x) k) = linfNorm (q - x) at hycone
  rw [← hxcone] at hxj
  rw [← hycone] at hyj
  simp only [PiLp.sub_apply] at hyj
  split_ifs with h
  · change x j - x k = 0
    cases s <;> simp only [Bool.false_eq_true, ↓reduceIte] at hxj hyj <;>
      linarith [neg_abs_le (x j), le_abs_self (x j),
        neg_abs_le (q j - x j), le_abs_self (q j - x j)]
  · change x j + x k = 0
    have hq : q j = -q k := heq.resolve_left h
    cases s <;> simp only [Bool.false_eq_true, ↓reduceIte] at hxj hyj <;>
      linarith [neg_abs_le (x j), le_abs_self (x j),
        neg_abs_le (q j - x j), le_abs_self (q j - x j)]

/-- A signed-cone interval with a boundary endpoint has zero volume. -/
theorem volume_coneInterval_linf_boundary {d : ℕ} (k : Fin d) (s : Bool)
    (q : Space d) (hq : q ∈ linfCone k s) (hboundary : q ∉ interior (linfCone k s)) :
    volume (coneInterval (linfCone k s) q) = 0 := by
  letI : Nonempty (Fin d) := ⟨k⟩
  by_cases hq0 : q = 0
  · subst q
    have hsub : coneInterval (linfCone k s) 0 ⊆ ({0} : Set (Space d)) := by
      intro x hx
      have hx' : -x ∈ linfCone k s := by simpa using hx.2
      exact linfCone_pointed k s x hx.1 hx'
    exact measure_mono_null hsub (measure_singleton 0)
  · obtain ⟨j, hj, heq⟩ := linfCone_facet_of_not_mem_interior k s q hq hq0 hboundary
    apply measure_mono_null (coneInterval_linf_facet_subset k s q j heq)
    split_ifs
    · exact (volume_coordinate_sum_diff_fiber j k hj 0).1
    · exact (volume_coordinate_sum_diff_fiber j k hj 0).2

/-- The expected cone-chain shape vanishes on the boundary of the cone. -/
theorem expectedConeShape_eq_zero_of_not_mem_interior {d : ℕ} (k : Fin d) (s : Bool)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → Set (Space d)} (hX : IsPoissonPointProcess P X volume)
    (q : Space d) (hq : q ∈ linfCone k s) (hboundary : q ∉ interior (linfCone k s)) :
    expectedConeShape k s hX q = 0 := by
  by_cases hq0 : q = 0
  · subst q
    exact expectedConeShape_zero k s hX
  obtain ⟨j, hj, heq⟩ := linfCone_facet_of_not_mem_interior k s q hq hq0 hboundary
  have hvolume (t : ℝ) : volume (coneInterval (linfCone k s) (t • q)) = 0 := by
    have heqt : (t • q) j = (t • q) k ∨ (t • q) j = -(t • q) k := by
      simp only [PiLp.smul_apply, smul_eq_mul]
      rcases heq with h | h
      · left; rw [h]
      · right; rw [h]; ring
    apply measure_mono_null (coneInterval_linf_facet_subset k s (t • q) j heqt)
    split_ifs
    · exact (volume_coordinate_sum_diff_fiber j k hj 0).1
    · exact (volume_coordinate_sum_diff_fiber j k hj 0).2
  have hz (t : ℝ) :
      (∫ ω, ((coneLongestChain (linfCone k s)
        (X ω ∩ coneInterval (linfCone k s) (t • q))).toNat : ℝ) ∂P) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [poisson_ae_avoids_null hX
      (isClosed_coneInterval_linf k s (t • q)).measurableSet (hvolume t)] with ω hω
    simp [hω, coneLongestChain_eq_chainHeight, Set.chainHeight_empty]
  apply tendsto_nhds_unique (expectedConeShape_tendsto k s hX q hq)
  simp [hz]

end ParetoPeeling.HigherDim
