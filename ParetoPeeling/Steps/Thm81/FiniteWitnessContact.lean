import ParetoPeeling.Steps.Thm81.PeelingFiniteWitness

/-! Finite-witness restrictions on lower tests. -/

open Set
open scoped Topology

namespace ParetoPeeling.HigherDim

/-- A lower test for a finite-witness function cannot increase in every
strict signed cone near the contact point. -/
theorem exists_cone_no_strict_increase_of_finiteWitness {d : ℕ} (i : Fin d)
    {b ψ : Space d → ℝ} (hb : HasFiniteWitnessProperty b)
    {x : Space d} {r : ℝ}
    (htest : ∀ y ∈ Metric.ball x r, ψ y ≤ b y) (heq : ψ x = b x) :
    ∃ ks : Fin d × Bool, ∀ y ∈ Metric.ball x r,
      y - x ∈ strictCone ks.1 ks.2 → ψ y ≤ ψ x := by
  classical
  by_contra h
  push Not at h
  choose z hzball hzcone hzgt using h
  let F : Finset (Space d) := Finset.univ.image z
  have hFn : F.Nonempty := ⟨z (i, true), Finset.mem_image.mpr ⟨(i, true), Finset.mem_univ _, rfl⟩⟩
  have hx : x ∈ interior (paretoHull linfNorm (F : Set (Space d))) := by
    apply mem_interior_paretoHull_of_strict
    intro ks
    exact ⟨z ks, Finset.mem_image.mpr ⟨ks, Finset.mem_univ _, rfl⟩, hzcone ks⟩
  obtain ⟨y, hyF, hyb⟩ := hb F hFn x hx
  obtain ⟨ks, _, rfl⟩ := Finset.mem_image.mp hyF
  have hψ := htest (z ks) (hzball ks)
  have hgt := hzgt ks
  linarith

end ParetoPeeling.HigherDim
