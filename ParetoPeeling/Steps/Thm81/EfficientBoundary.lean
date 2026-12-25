import ParetoPeeling.Steps.Thm81.HullNecessity
import ParetoPeeling.Steps.Thm81.PeelShift
import ParetoPeeling.Proofs.Thm81.ComparisonDecrease

/-! Boundary geometry of ℓ∞-efficient domains. -/

open Set Filter
open scoped Topology

namespace ParetoPeeling.HigherDim

/-- A cloud contained in the closure of an efficient domain has zero height
outside the domain. -/
theorem height_eq_zero_outside_efficient {d : ℕ} {U A : Set (Space d)}
    (hEff : IsParetoEfficient linfNorm U) (hA : A ⊆ closure U)
    {x : Space d} (hx : x ∉ U) : height linfNorm A x = 0 := by
  have hnot : x ∉ interior (peel linfNorm A 1) := by
    intro h
    have hhull : x ∈ interior (paretoHull linfNorm (closure U)) := by
      apply interior_mono (paretoHull_mono linfNorm hA)
      simpa [peel] using h
    exact hx (hEff ▸ hhull)
  apply Set.encard_eq_zero.mpr
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro k hk
  exact hnot (interior_peel_antitone linfNorm A hk.1 hk.2)

/-- Rescaled heights of clouds supported in the closure of an efficient
domain vanish outside that domain. -/
theorem rescaledHeight_eq_zero_outside_efficient {d : ℕ} {U A : Set (Space d)}
    (hEff : IsParetoEfficient linfNorm U) (hA : A ⊆ closure U)
    {x : Space d} (hx : x ∉ U) (n : ℕ) : rescaledHeight linfNorm n A x = 0 := by
  simp [rescaledHeight, heightReal, height_eq_zero_outside_efficient hEff hA hx]

/-- Every point outside an open efficient domain has a signed cone based at
that point which does not meet the domain. -/
theorem exists_linfCone_avoiding_open_efficient {d : ℕ} {U : Set (Space d)}
    (hU : IsOpen U) (hEff : IsParetoEfficient linfNorm U)
    {x : Space d} (hx : x ∉ U) :
    ∃ ks : Fin d × Bool, ∀ z ∈ U, z - x ∉ linfCone ks.1 ks.2 := by
  classical
  have hnot : x ∉ interior (paretoHull linfNorm (closure U)) := by
    intro h
    exact hx (hEff ▸ h)
  have hn : ¬ ∀ ks : Fin d × Bool, ∃ a ∈ closure U, a - x ∈ strictCone ks.1 ks.2 := by
    intro h
    exact hnot (mem_interior_paretoHull_of_strict h)
  push Not at hn
  obtain ⟨ks, hks⟩ := hn
  refine ⟨ks, ?_⟩
  intro z hz hcone
  let e : Space d := EuclideanSpace.single ks.1 (boolSgn ks.2)
  have he : e ∈ strictCone ks.1 ks.2 := single_mem_strictCone ks.1 ks.2
  have hcont : Continuous fun t : ℝ => z + t • e := by fun_prop
  have hnear : (fun t : ℝ => z + t • e) ⁻¹' U ∈ nhds (0 : ℝ) :=
    (hU.preimage hcont).mem_nhds (by simpa using hz)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hnear
  have ht : 0 < ε / 2 := by positivity
  have htball : (ε / 2 : ℝ) ∈ Metric.ball 0 ε := by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos ht]
    linarith
  have hzu : z + (ε / 2) • e ∈ U := hball htball
  apply hks (z + (ε / 2) • e) (subset_closure hzu)
  have hq : signedCoord ks.1 ks.2 (z - x) = linfNorm (z - x) := hcone
  have hstrict := strictCone_add_linfCone hq he (show (0 : ℝ) ≤ 1 by norm_num) ht
  have hstrict' : (z - x) + (ε / 2) • e ∈ strictCone ks.1 ks.2 := by simpa using hstrict
  convert hstrict' using 1
  abel

end ParetoPeeling.HigherDim
