import ParetoPeeling.Steps.Thm81.ConeHamiltonianHomogeneity
import Mathlib.Analysis.Convex.Continuous

/-! Concavity of the cone Hamiltonian on the dual cone. -/

open Set Filter
open scoped InnerProductSpace Topology

namespace ParetoPeeling.HigherDim

/-- The dual cone is convex. -/
theorem convex_dualCone {d : ℕ} (K : Set (Space d)) : Convex ℝ (dualCone K) := by
  intro x hx y hy a b ha hb _ q hq
  simp only [inner_add_left, real_inner_smul_left]
  exact add_nonneg (mul_nonneg ha (hx q hq)) (mul_nonneg hb (hy q hq))

/-- The dual cone is closed. -/
theorem isClosed_dualCone {d : ℕ} (K : Set (Space d)) : IsClosed (dualCone K) := by
  have heq : dualCone K = ⋂ q : K, {p : Space d | 0 ≤ ⟪p, (q : Space d)⟫_ℝ} := by
    ext p
    simp [dualCone]
  rw [heq]
  apply isClosed_iInter
  intro q
  apply isClosed_le continuous_const
  fun_prop

/-- The cone Hamiltonian is concave on the dual cone. -/
theorem coneHamiltonian_concaveOn_dual {d : ℕ} (K : Set (Space d))
    (g : Space d → ℝ) (hK : (interior K).Nonempty)
    (hg : ∀ q ∈ interior K, 0 < g q) :
    ConcaveOn ℝ (dualCone K) (coneHamiltonian K g) := by
  refine ⟨convex_dualCone K, ?_⟩
  intro x hx y hy a b ha hb hab
  have hz : a • x + b • y ∈ dualCone K := convex_dualCone K hx hy ha hb hab
  unfold coneHamiltonian
  rw [if_pos hx, if_pos hy, if_pos hz]
  apply le_csInf
  · obtain ⟨q, hq⟩ := hK
    exact ⟨_, q, hq, rfl⟩
  · rintro r ⟨q, hq, rfl⟩
    have hxB : BddBelow {r : ℝ | ∃ q ∈ interior K, r = ⟪x, q⟫_ℝ / g q} := by
      refine ⟨0, ?_⟩
      rintro _ ⟨q, hq, rfl⟩
      exact div_nonneg (hx q (interior_subset hq)) (hg q hq).le
    have hyB : BddBelow {r : ℝ | ∃ q ∈ interior K, r = ⟪y, q⟫_ℝ / g q} := by
      refine ⟨0, ?_⟩
      rintro _ ⟨q, hq, rfl⟩
      exact div_nonneg (hy q (interior_subset hq)) (hg q hq).le
    have hxq := csInf_le hxB ⟨q, hq, rfl⟩
    have hyq := csInf_le hyB ⟨q, hq, rfl⟩
    simp only [inner_add_left, real_inner_smul_left, add_div, mul_div_assoc, smul_eq_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left hxq ha) (mul_le_mul_of_nonneg_left hyq hb)

/-- Cone Hamiltonians are continuous in the interior of the dual cone. -/
theorem coneHamiltonian_continuousOn_interior_dual {d : ℕ} (K : Set (Space d))
    (g : Space d → ℝ) (hK : (interior K).Nonempty)
    (hg : ∀ q ∈ interior K, 0 < g q) :
    ContinuousOn (coneHamiltonian K g) (interior (dualCone K)) :=
  (coneHamiltonian_concaveOn_dual K g hK hg).continuousOn_interior

/-- A cone Hamiltonian is continuous at a zero in the dual cone. -/
theorem coneHamiltonian_continuousAt_of_eq_zero {d : ℕ} (K : Set (Space d))
    (g : Space d → ℝ) (hK : (interior K).Nonempty)
    (hg : ∀ q ∈ interior K, 0 < g q) (p : Space d)
    (hp : p ∈ dualCone K) (hpzero : coneHamiltonian K g p = 0) :
    ContinuousAt (coneHamiltonian K g) p := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hInf : sInf {r : ℝ | ∃ q ∈ interior K, r = ⟪p, q⟫_ℝ / g q} = 0 := by
    simpa [coneHamiltonian, hp] using hpzero
  have hne : {r : ℝ | ∃ q ∈ interior K, r = ⟪p, q⟫_ℝ / g q}.Nonempty := by
    obtain ⟨q, hq⟩ := hK
    exact ⟨_, q, hq, rfl⟩
  obtain ⟨_, ⟨q, hq, rfl⟩, hqsmall⟩ := exists_lt_of_csInf_lt hne (by rw [hInf]; exact hε)
  have hcont : ContinuousAt (fun x : Space d => ⟪x, q⟫_ℝ / g q) p := by
    fun_prop
  have hevent : ∀ᶠ x in 𝓝 p, ⟪x, q⟫_ℝ / g q < ε :=
    hcont.eventually_lt continuousAt_const hqsmall
  filter_upwards [hevent] with x hx
  rw [hpzero, Real.dist_eq, sub_zero, abs_of_nonneg (compCore_coneHamiltonian_nonneg hg x)]
  by_cases hxd : x ∈ dualCone K
  · have hbdd : BddBelow {r : ℝ | ∃ q ∈ interior K, r = ⟪x, q⟫_ℝ / g q} := by
      refine ⟨0, ?_⟩
      rintro _ ⟨z, hz, rfl⟩
      exact div_nonneg (hxd z (interior_subset hz)) (hg z hz).le
    have hle : coneHamiltonian K g x ≤ ⟪x, q⟫_ℝ / g q := by
      unfold coneHamiltonian
      rw [if_pos hxd]
      exact csInf_le hbdd ⟨q, hq, rfl⟩
    exact lt_of_le_of_lt hle hx
  · simpa [coneHamiltonian, hxd] using hε

/-- Boundary vanishing gives continuity of the zero-extended cone Hamiltonian. -/
theorem coneHamiltonian_continuous_of_boundary_zero {d : ℕ} (K : Set (Space d))
    (g : Space d → ℝ) (hK : (interior K).Nonempty)
    (hg : ∀ q ∈ interior K, 0 < g q)
    (hzero : ∀ p ∈ dualCone K, p ∉ interior (dualCone K) → coneHamiltonian K g p = 0) :
    Continuous (coneHamiltonian K g) := by
  rw [continuous_iff_continuousAt]
  intro p
  by_cases hp : p ∈ dualCone K
  · by_cases hi : p ∈ interior (dualCone K)
    · exact (coneHamiltonian_continuousOn_interior_dual K g hK hg p hi).continuousAt
        (isOpen_interior.mem_nhds hi)
    · exact coneHamiltonian_continuousAt_of_eq_zero K g hK hg p hp (hzero p hp hi)
  · apply (continuousAt_const : ContinuousAt (fun _ : Space d => (0 : ℝ)) p).congr
    filter_upwards [(isClosed_dualCone K).isOpen_compl.mem_nhds hp] with x hx
    change x ∉ dualCone K at hx
    rw [coneHamiltonian, if_neg hx]

end ParetoPeeling.HigherDim
