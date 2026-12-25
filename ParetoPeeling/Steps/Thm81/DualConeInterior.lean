import ParetoPeeling.Steps.Thm81.ConeGeneratorBasis
import ParetoPeeling.Steps.Thm81.ConeHamiltonianConcavity

/-! Strict positivity and interior points of dual cones. -/

open Set Filter
open scoped InnerProductSpace Topology

namespace ParetoPeeling.HigherDim

/-- Strict positivity on a closed cone's unit section gives a uniform bound. -/
theorem exists_uniform_inner_lower_bound {d : ℕ} (K : Set (Space d))
    (hclosed : IsClosed K) (hne : (Metric.sphere (0 : Space d) 1 ∩ K).Nonempty)
    (p : Space d) (hp : ∀ q ∈ K, q ≠ 0 → 0 < ⟪p, q⟫_ℝ) :
    ∃ c : ℝ, 0 < c ∧ ∀ q ∈ Metric.sphere (0 : Space d) 1 ∩ K, c ≤ ⟪p, q⟫_ℝ := by
  have hcompact := (isCompact_sphere (0 : Space d) 1).inter_right hclosed
  have hcont : Continuous (fun q : Space d => ⟪p, q⟫_ℝ) := by fun_prop
  obtain ⟨q, hq, hmin⟩ := hcompact.exists_isMinOn hne hcont.continuousOn
  refine ⟨⟪p, q⟫_ℝ, hp q hq.2 ?_, hmin⟩
  intro hq0
  subst q
  simp at hq

/-- Strict positivity on a closed cone, away from its vertex, puts a vector
in the interior of its dual. -/
theorem mem_interior_dualCone_of_strict {d : ℕ} (K : Set (Space d))
    (hclosed : IsClosed K)
    (hsmul : ∀ q ∈ K, ∀ t : ℝ, 0 ≤ t → t • q ∈ K)
    (hne : ∃ q ∈ K, q ≠ 0) (p : Space d)
    (hp : ∀ q ∈ K, q ≠ 0 → 0 < ⟪p, q⟫_ℝ) : p ∈ interior (dualCone K) := by
  have hnorm : ∀ q : Space d, q ≠ 0 → ‖(‖q‖⁻¹ : ℝ) • q‖ = 1 := by
    intro q hq
    simp [norm_smul, norm_ne_zero_iff.mpr hq]
  have hsphere : (Metric.sphere (0 : Space d) 1 ∩ K).Nonempty := by
    obtain ⟨q, hq, hq0⟩ := hne
    refine ⟨(‖q‖⁻¹ : ℝ) • q, ?_, hsmul q hq _ (inv_nonneg.mpr (norm_nonneg q))⟩
    simpa [Metric.mem_sphere, dist_zero_right] using hnorm q hq0
  obtain ⟨c, hc, hbound⟩ := exists_uniform_inner_lower_bound K hclosed hsphere p hp
  apply mem_interior_iff_mem_nhds.mpr
  apply mem_of_superset (Metric.ball_mem_nhds p hc)
  intro y hy q hq
  by_cases hq0 : q = 0
  · simp [hq0]
  let z := (‖q‖⁻¹ : ℝ) • q
  have hzK : z ∈ K := hsmul q hq _ (inv_nonneg.mpr (norm_nonneg q))
  have hzNorm : ‖z‖ = 1 := hnorm q hq0
  have hzSphere : z ∈ Metric.sphere (0 : Space d) 1 := by
    simpa [Metric.mem_sphere, dist_zero_right] using hzNorm
  have hlow := hbound z ⟨hzSphere, hzK⟩
  have hnear : ‖y - p‖ < c := by simpa [Metric.mem_ball, dist_eq_norm] using hy
  have hinner := abs_real_inner_le_norm (y - p) z
  simp only [hzNorm, mul_one] at hinner
  have hbound' : |⟪y - p, z⟫_ℝ| < c := lt_of_le_of_lt hinner hnear
  have hzpos : 0 ≤ ⟪y, z⟫_ℝ := by
    rw [inner_sub_left] at hbound'
    have := (abs_lt.mp hbound').1
    linarith
  dsimp [z] at hzpos
  rw [real_inner_smul_right] at hzpos
  exact nonneg_of_mul_nonneg_right hzpos (inv_pos.mpr (norm_pos_iff.mpr hq0))

/-- A signed supremum-norm cone contains a nonzero vector. -/
theorem linfCone_exists_ne_zero {d : ℕ} (k : Fin d) (s : Bool) :
    ∃ q ∈ linfCone k s, q ≠ 0 := by
  let q : Space d := WithLp.toLp 2 (fun j => if j = k then (if s then 1 else -1) else 0)
  have hq : q ∈ interior (linfCone k s) := by
    apply mem_interior_linfCone_of_strict k s q
    · dsimp [q]; cases s <;> norm_num
    · intro j hj
      dsimp [q]; cases s <;> simp [hj]
  refine ⟨q, interior_subset hq, ?_⟩
  intro hz
  have hz' := congrArg (fun z : Space d => z k) hz
  dsimp [q] at hz'
  cases s <;> norm_num at hz'

/-- A positive signed-cone Hamiltonian lies in the interior of the dual cone. -/
theorem mem_interior_dualCone_of_coneHamiltonian_pos {d : ℕ}
    (g : (Fin d × Bool) → Space d → ℝ) (hg : HasNormalizedConeShapes g)
    (ks : Fin d × Bool) (p : Space d)
    (hp : 0 < coneHamiltonian (linfCone ks.1 ks.2) (g ks) p) :
    p ∈ interior (dualCone (linfCone ks.1 ks.2)) := by
  apply mem_interior_dualCone_of_strict _ (isClosed_linfCone ks.1 ks.2)
  · intro q hq t ht
    exact linfCone_smul_mem ks.1 ks.2 hq ht
  · exact linfCone_exists_ne_zero ks.1 ks.2
  · exact coneBoundaryVanishing_of_normalized_shapes g hg ks p hp

/-- Signed-cone Hamiltonians are continuous on the whole space. -/
theorem continuous_linfConeHamiltonian {d : ℕ}
    (g : (Fin d × Bool) → Space d → ℝ) (hg : HasNormalizedConeShapes g)
    (ks : Fin d × Bool) :
    Continuous (coneHamiltonian (linfCone ks.1 ks.2) (g ks)) := by
  apply coneHamiltonian_continuous_of_boundary_zero _ _
    (linfCone_interior_nonempty ks.1 ks.2) (hg ks).2.2.1
  intro p _ hnot
  have hn := compCore_coneHamiltonian_nonneg (hg ks).2.2.1 p
  by_contra hz
  exact hnot (mem_interior_dualCone_of_coneHamiltonian_pos g hg ks p (lt_of_le_of_ne hn (Ne.symm hz)))

/-- The maximum of the signed-cone Hamiltonians is continuous. -/
theorem continuous_chainHamiltonian {d : ℕ}
    (g : (Fin d × Bool) → Space d → ℝ) (hg : HasNormalizedConeShapes g) :
    Continuous (chainHamiltonian g) := by
  let f : Space d → (Fin d × Bool) → ℝ := fun p ks =>
    coneHamiltonian (linfCone ks.1 ks.2) (g ks) p ^ d
  have hf : Continuous (Function.uncurry f) := by
    rw [continuous_prod_of_discrete_right]
    intro ks
    exact (continuous_linfConeHamiltonian g hg ks).pow d
  have h := (isCompact_univ : IsCompact (Set.univ : Set (Fin d × Bool))).continuous_sSup (f := f) hf
  change Continuous (fun p => sSup (Set.range (fun ks : Fin d × Bool =>
    coneHamiltonian (linfCone ks.1 ks.2) (g ks) p ^ d)))
  simpa only [Set.image_univ] using h

/-- The Hamiltonian of the normalized cone shapes has the required properties. -/
theorem thm81HamiltonianStep_holds : Thm81HamiltonianStep := by
  intro d hd g hg
  refine ⟨continuous_chainHamiltonian g hg, chainHamiltonian_nonneg g hg, ?_, ?_⟩
  · exact chainHamiltonian_neg g hg
  · intro t ht p
    exact chainHamiltonian_smul_nonneg g p ht

end ParetoPeeling.HigherDim
