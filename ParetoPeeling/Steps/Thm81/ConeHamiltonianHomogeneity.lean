import ParetoPeeling.Steps.Thm81.NormalizedShapeProperties
import ParetoPeeling.Proofs.Thm81.CompCoreHamiltonian
import Mathlib.Data.Real.Pointwise

/-! Positive homogeneity of cone and chain Hamiltonians. -/

open Set
open scoped InnerProductSpace Pointwise

namespace ParetoPeeling.HigherDim

private theorem coneRatioSet_smul {d : ℕ} (K : Set (Space d))
    (g : Space d → ℝ) (p : Space d) (t : ℝ) :
    {r : ℝ | ∃ q ∈ interior K, r = ⟪t • p, q⟫_ℝ / g q} =
      t • {r : ℝ | ∃ q ∈ interior K, r = ⟪p, q⟫_ℝ / g q} := by
  ext r
  constructor
  · rintro ⟨q, hq, rfl⟩
    refine Set.mem_smul_set.mpr ⟨⟪p, q⟫_ℝ / g q, ⟨q, hq, rfl⟩, ?_⟩
    simp [real_inner_smul_left, mul_div_assoc]
  · intro hr
    obtain ⟨v, ⟨q, hq, rfl⟩, hv⟩ := Set.mem_smul_set.mp hr
    refine ⟨q, hq, ?_⟩
    simpa [real_inner_smul_left, mul_div_assoc] using hv.symm

/-- A cone Hamiltonian is homogeneous of degree one for nonnegative scalars. -/
theorem coneHamiltonian_smul_nonneg {d : ℕ} (K : Set (Space d))
    (g : Space d → ℝ) (p : Space d) {t : ℝ} (ht : 0 ≤ t) :
    coneHamiltonian K g (t • p) = t * coneHamiltonian K g p := by
  have hratio : sInf {r : ℝ | ∃ q ∈ interior K, r = ⟪t • p, q⟫_ℝ / g q} =
      t * sInf {r : ℝ | ∃ q ∈ interior K, r = ⟪p, q⟫_ℝ / g q} := by
    rw [coneRatioSet_smul, Real.sInf_smul_of_nonneg ht]
    rfl
  rcases ht.eq_or_lt with rfl | ht
  · simp only [zero_smul, zero_mul]
    unfold coneHamiltonian
    have hz : (0 : Space d) ∈ dualCone K := by simp [dualCone]
    rw [if_pos hz]
    simpa using hratio
  · have hdual : t • p ∈ dualCone K ↔ p ∈ dualCone K := by
      simp only [dualCone, mem_setOf_eq, real_inner_smul_left]
      constructor
      · intro h q hq
        exact nonneg_of_mul_nonneg_left (by simpa [mul_comm] using h q hq) ht
      · intro h q hq
        exact mul_nonneg ht.le (h q hq)
    unfold coneHamiltonian
    rw [hdual]
    split_ifs <;> simp_all

/-- The maximum of the degree-one cone Hamiltonians to the `d`th power is
homogeneous of degree `d`. -/
theorem chainHamiltonian_smul_nonneg {d : ℕ}
    (g : (Fin d × Bool) → Space d → ℝ) (p : Space d) {t : ℝ} (ht : 0 ≤ t) :
    chainHamiltonian g (t • p) = t ^ d * chainHamiltonian g p := by
  unfold chainHamiltonian
  have hset : Set.range (fun ks : Fin d × Bool =>
      coneHamiltonian (linfCone ks.1 ks.2) (g ks) (t • p) ^ d) =
      (t ^ d) • Set.range (fun ks : Fin d × Bool =>
        coneHamiltonian (linfCone ks.1 ks.2) (g ks) p ^ d) := by
    ext r
    constructor
    · rintro ⟨ks, rfl⟩
      refine Set.mem_smul_set.mpr ⟨_, ⟨ks, rfl⟩, ?_⟩
      simp [coneHamiltonian_smul_nonneg _ _ _ ht, mul_pow]
    · intro hr
      obtain ⟨v, ⟨ks, rfl⟩, hv⟩ := Set.mem_smul_set.mp hr
      refine ⟨ks, ?_⟩
      simpa [coneHamiltonian_smul_nonneg _ _ _ ht, mul_pow] using hv
  rw [hset, Real.sSup_smul_of_nonneg (pow_nonneg ht _)]
  rfl

/-- The chain Hamiltonian is nonnegative for normalized cone shapes. -/
theorem chainHamiltonian_nonneg {d : ℕ}
    (g : (Fin d × Bool) → Space d → ℝ) (hg : HasNormalizedConeShapes g)
    (p : Space d) : 0 ≤ chainHamiltonian g p := by
  unfold chainHamiltonian
  apply Real.sSup_nonneg
  rintro _ ⟨ks, rfl⟩
  exact pow_nonneg (compCore_coneHamiltonian_nonneg (hg ks).2.2.1 p) _

private theorem neg_mem_interior_linfCone_iff {d : ℕ} (k : Fin d) (s : Bool)
    (q : Space d) : -q ∈ interior (linfCone k (!s)) ↔ q ∈ interior (linfCone k s) := by
  have hset : (fun x : Space d => -x) ⁻¹' linfCone k (!s) = linfCone k s := by
    ext x
    exact neg_mem_linfCone_iff k s x
  have h := (Homeomorph.neg (Space d)).preimage_interior (linfCone k (!s))
  change (fun x : Space d => -x) ⁻¹' interior (linfCone k (!s)) =
    interior ((fun x : Space d => -x) ⁻¹' linfCone k (!s)) at h
  rw [hset] at h
  exact Set.ext_iff.mp h q

/-- Negating the gradient interchanges opposite signed-cone Hamiltonians. -/
theorem coneHamiltonian_reflect {d : ℕ} (k : Fin d) (s : Bool)
    (g : (Fin d × Bool) → Space d → ℝ) (hg : HasNormalizedConeShapes g)
    (p : Space d) :
    coneHamiltonian (linfCone k (!s)) (g (k, !s)) (-p) =
      coneHamiltonian (linfCone k s) (g (k, s)) p := by
  have hdual : -p ∈ dualCone (linfCone k (!s)) ↔ p ∈ dualCone (linfCone k s) := by
    constructor
    · intro h q hq
      have h' := h (-q) ((neg_mem_linfCone_iff k s q).2 hq)
      simpa using h'
    · intro h q hq
      have hq' : -q ∈ linfCone k s := by
        simpa using (neg_mem_linfCone_iff k (!s) q).2 hq
      have h' := h (-q) hq'
      simpa using h'
  have hratio : {r : ℝ | ∃ q ∈ interior (linfCone k (!s)),
      r = ⟪-p, q⟫_ℝ / g (k, !s) q} =
      {r : ℝ | ∃ q ∈ interior (linfCone k s), r = ⟪p, q⟫_ℝ / g (k, s) q} := by
    ext r
    constructor
    · rintro ⟨q, hq, rfl⟩
      have hqi : -q ∈ interior (linfCone k s) := by
        simpa using (neg_mem_interior_linfCone_iff k (!s) q).2 hq
      refine ⟨-q, hqi, ?_⟩
      have hs := normalizedConeShape_reflect k s g hg (-q) (interior_subset hqi)
      simpa using congrArg (fun z : ℝ => ⟪-p, q⟫_ℝ / z) hs
    · rintro ⟨q, hq, rfl⟩
      refine ⟨-q, (neg_mem_interior_linfCone_iff k s q).2 hq, ?_⟩
      have hs := normalizedConeShape_reflect k s g hg q (interior_subset hq)
      simpa using (congrArg (fun z : ℝ => ⟪p, q⟫_ℝ / z) hs).symm
  unfold coneHamiltonian
  rw [hdual]
  split_ifs <;> simp_all

/-- The chain Hamiltonian is even. -/
theorem chainHamiltonian_neg {d : ℕ}
    (g : (Fin d × Bool) → Space d → ℝ) (hg : HasNormalizedConeShapes g)
    (p : Space d) : chainHamiltonian g (-p) = chainHamiltonian g p := by
  unfold chainHamiltonian
  congr 1
  ext r
  constructor
  · rintro ⟨⟨k, s⟩, rfl⟩
    refine ⟨(k, !s), ?_⟩
    simpa using (congrArg (fun x : ℝ => x ^ d) (coneHamiltonian_reflect k (!s) g hg p)).symm
  · rintro ⟨⟨k, s⟩, rfl⟩
    refine ⟨(k, !s), ?_⟩
    simpa using congrArg (fun x : ℝ => x ^ d) (coneHamiltonian_reflect k s g hg p)

/-- A dual gradient has zero cone Hamiltonian if the normalized pairings can
be made arbitrarily small in the cone interior. -/
theorem coneHamiltonian_eq_zero_of_ratio_small {d : ℕ} (K : Set (Space d))
    (g : Space d → ℝ) (p : Space d) (hp : p ∈ dualCone K)
    (hg : ∀ q ∈ interior K, 0 < g q)
    (hsmall : ∀ ε : ℝ, 0 < ε → ∃ q ∈ interior K, ⟪p, q⟫_ℝ / g q < ε) :
    coneHamiltonian K g p = 0 := by
  have hnonneg := compCore_coneHamiltonian_nonneg hg p
  apply le_antisymm ?_ hnonneg
  by_contra h
  have hpos : 0 < coneHamiltonian K g p := lt_of_not_ge h
  obtain ⟨q, hq, hqsmall⟩ := hsmall _ hpos
  have hbdd : BddBelow {r : ℝ | ∃ q ∈ interior K, r = ⟪p, q⟫_ℝ / g q} := by
    refine ⟨0, ?_⟩
    rintro _ ⟨q, hq, rfl⟩
    exact div_nonneg (hp q (interior_subset hq)) (hg q hq).le
  have hle : coneHamiltonian K g p ≤ ⟪p, q⟫_ℝ / g q := by
    unfold coneHamiltonian
    rw [if_pos hp]
    exact csInf_le hbdd ⟨q, hq, rfl⟩
  exact (not_lt_of_ge hle) hqsmall

end ParetoPeeling.HigherDim
