import ParetoPeeling.Steps.Thm81.ConeInterior
import ParetoPeeling.Steps.Thm81.HullNecessity

/-! The strict signed cone is the interior of the corresponding closed cone. -/

open Set Filter
open scoped Topology

namespace ParetoPeeling.HigherDim

/-- Interior signed-cone vectors satisfy strict coordinate dominance. -/
theorem mem_strictCone_of_mem_interior_linfCone {d : ℕ} (k : Fin d) (s : Bool)
    {x : Space d} (hx : x ∈ interior (linfCone k s)) : x ∈ strictCone k s := by
  classical
  let e : Space d := WithLp.toLp 2 (fun j => if j = k then boolSgn s else 0)
  have he : e k = boolSgn s := by simp [e]
  have hc : Continuous fun t : ℝ => x - t • e := by fun_prop
  have hn : (fun t : ℝ => x - t • e) ⁻¹' interior (linfCone k s) ∈ nhds (0 : ℝ) :=
    (isOpen_interior.preimage hc).mem_nhds (by simpa using hx)
  obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.mp hn
  have ht : 0 < ε / 2 := by positivity
  have hball : (ε / 2 : ℝ) ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos ht]
    linarith
  have hxcone : x ∈ linfCone k s := interior_subset hx
  have hycone : x - (ε / 2) • e ∈ linfCone k s := interior_subset (hb hball)
  apply mem_strictCone_of_shift_improves k s x ht
  change linfNorm (x - (ε / 2) • e) < linfNorm x
  change (if s then (x - (ε / 2) • e) k else -(x - (ε / 2) • e) k) = _ at hycone
  change (if s then x k else -x k) = _ at hxcone
  simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, he] at hycone
  cases s <;> simp [boolSgn] at hycone hxcone <;> linarith

/-- The open strict cone agrees with the topological interior of the signed cone. -/
theorem strictCone_eq_interior_linfCone {d : ℕ} (k : Fin d) (s : Bool) :
    strictCone k s = interior (linfCone k s) := by
  ext x
  constructor
  · intro hx
    exact mem_interior_linfCone_of_strict k s x (by simpa [signedCoord] using hx.1)
      (by simpa [signedCoord] using hx.2)
  · exact mem_strictCone_of_mem_interior_linfCone k s

end ParetoPeeling.HigherDim
