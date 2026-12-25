import ParetoPeeling.Steps.Thm81.ActiveConeCoordinates

/-! Classification of gradients with more than one active signed cone. -/

open scoped InnerProductSpace BigOperators

namespace ParetoPeeling.HigherDim

/-- The polar-cone criterion for an active signed cone. -/
theorem active_cone_iff_coordinate_sum {d : ℕ} (k : Fin d) (s : Bool)
    (p : Space d) :
    (∀ q ∈ linfCone k s, ⟪p, q⟫_ℝ ≤ 0) ↔
      signedCoord k s p + ∑ i ∈ Finset.univ.erase k, |p i| ≤ 0 := by
  constructor
  · exact active_cone_coordinate_sum_le k s p
  · intro hp q hq
    have hnorm : 0 ≤ linfNorm q := norm_nonneg _
    have hqk : signedCoord k s q = linfNorm q := hq
    have hmain : p k * q k = signedCoord k s p * linfNorm q := by
      rw [← hqk, signedCoord_eq_boolSgn, signedCoord_eq_boolSgn]
      calc
        p k * q k = (boolSgn s * boolSgn s) * (p k * q k) := by rw [boolSgn_mul_self, one_mul]
        _ = (boolSgn s * p k) * (boolSgn s * q k) := by ring
    have hterm : ∀ i ∈ Finset.univ.erase k,
        p i * q i ≤ |p i| * linfNorm q := by
      intro i hi
      calc
        p i * q i ≤ |p i * q i| := le_abs_self _
        _ = |p i| * |q i| := abs_mul _ _
        _ ≤ |p i| * linfNorm q :=
          mul_le_mul_of_nonneg_left (abs_coord_le_linfNorm q i) (abs_nonneg _)
    have hsum := Finset.sum_le_sum hterm
    have hsplit := Finset.add_sum_erase Finset.univ (fun i => p i * q i) (Finset.mem_univ k)
    have hinner : ⟪p, q⟫_ℝ = ∑ i, p i * q i := by
      simp [PiLp.inner_apply, mul_comm]
    rw [hinner, ← hsplit, hmain]
    rw [← Finset.sum_mul] at hsum
    have hprod := mul_nonpos_of_nonpos_of_nonneg hp hnorm
    nlinarith

/-- The magnitudes away from an active coordinate sum to at most its magnitude. -/
theorem active_cone_abs_sum_le {d : ℕ} (k : Fin d) (s : Bool)
    (p : Space d) (hactive : ∀ q ∈ linfCone k s, ⟪p, q⟫_ℝ ≤ 0) :
    (∑ i ∈ Finset.univ.erase k, |p i|) ≤ |p k| := by
  have h := active_cone_coordinate_sum_le k s p hactive
  have habs : |signedCoord k s p| = |p k| := by
    rw [signedCoord_eq_boolSgn, abs_mul, boolSgn_abs, one_mul]
  have hlow := neg_abs_le (signedCoord k s p)
  rw [habs] at hlow
  linarith

/-- Two distinct active coordinates have equal magnitude and support the gradient. -/
theorem two_active_cones_gradient_support {d : ℕ} (k j : Fin d) (s t : Bool)
    (p : Space d) (hkj : k ≠ j)
    (hk : ∀ q ∈ linfCone k s, ⟪p, q⟫_ℝ ≤ 0)
    (hj : ∀ q ∈ linfCone j t, ⟪p, q⟫_ℝ ≤ 0) :
    |p k| = |p j| ∧ ∀ i, i ≠ k → i ≠ j → p i = 0 := by
  have hkbound := active_cone_abs_sum_le k s p hk
  have hjbound := active_cone_abs_sum_le j t p hj
  have hjmem : j ∈ Finset.univ.erase k := Finset.mem_erase.mpr ⟨hkj.symm, Finset.mem_univ j⟩
  have hkmem : k ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hkj, Finset.mem_univ k⟩
  have hsplit := Finset.add_sum_erase (Finset.univ.erase k) (fun i => |p i|) hjmem
  have hkle : |p k| ≤ ∑ i ∈ Finset.univ.erase j, |p i| :=
    Finset.single_le_sum (f := fun i => |p i|) (fun _ _ => abs_nonneg _) hkmem
  have hremnonneg : 0 ≤ ∑ i ∈ (Finset.univ.erase k).erase j, |p i| :=
    Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  have hrem : (∑ i ∈ (Finset.univ.erase k).erase j, |p i|) = 0 := by
    linarith
  have heq : |p k| = |p j| := by linarith
  refine ⟨heq, ?_⟩
  intro i hik hij
  have himem : i ∈ (Finset.univ.erase k).erase j :=
    Finset.mem_erase.mpr ⟨hij, Finset.mem_erase.mpr ⟨hik, Finset.mem_univ i⟩⟩
  have hiabs : |p i| = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => abs_nonneg _)).mp hrem i himem
  exact abs_eq_zero.mp hiabs

/-- A nonzero active gradient has a nonzero active coordinate. -/
theorem active_cone_coordinate_ne_zero {d : ℕ} (k : Fin d) (s : Bool)
    {p : Space d} (hp : p ≠ 0)
    (hactive : ∀ q ∈ linfCone k s, ⟪p, q⟫_ℝ ≤ 0) : p k ≠ 0 := by
  intro hk
  have hbound := active_cone_abs_sum_le k s p hactive
  rw [hk, abs_zero] at hbound
  have hsum : (∑ i ∈ Finset.univ.erase k, |p i|) = 0 :=
    le_antisymm hbound (Finset.sum_nonneg (fun _ _ => abs_nonneg _))
  apply hp
  ext i
  by_cases hi : i = k
  · simp [hi, hk]
  · have himem : i ∈ Finset.univ.erase k := Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩
    have hz : |p i| = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => abs_nonneg _)).mp hsum i himem
    simpa using abs_eq_zero.mp hz

/-- The signed coordinate of a nonzero active gradient equals its negative magnitude. -/
theorem active_cone_signedCoord_eq_neg_abs {d : ℕ} (k : Fin d) (s : Bool)
    {p : Space d} (hp : p ≠ 0)
    (hactive : ∀ q ∈ linfCone k s, ⟪p, q⟫_ℝ ≤ 0) :
    signedCoord k s p = -|p k| := by
  have hk := active_cone_coordinate_ne_zero k s hp hactive
  have hbound := active_cone_coordinate_sum_le k s p hactive
  have hsum : 0 ≤ ∑ i ∈ Finset.univ.erase k, |p i| :=
    Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  have habs : |signedCoord k s p| = |p k| := by
    rw [signedCoord_eq_boolSgn, abs_mul, boolSgn_abs, one_mul]
  have hne : signedCoord k s p ≠ 0 := by
    intro hz
    rw [hz, abs_zero] at habs
    exact hk (abs_eq_zero.mp habs.symm)
  have hneg : signedCoord k s p < 0 := lt_of_le_of_ne (by linarith) hne
  rw [signedCoord_eq_boolSgn] at hneg ⊢
  exact boolSgn_mul_eq_neg_abs s hneg

/-- A nonzero gradient cannot activate cones at three distinct coordinates. -/
theorem no_three_distinct_active_cones {d : ℕ} (k j i : Fin d) (s t u : Bool)
    {p : Space d} (hp : p ≠ 0) (hkj : k ≠ j) (hik : i ≠ k) (hij : i ≠ j)
    (hk : ∀ q ∈ linfCone k s, ⟪p, q⟫_ℝ ≤ 0)
    (hj : ∀ q ∈ linfCone j t, ⟪p, q⟫_ℝ ≤ 0)
    (hi : ∀ q ∈ linfCone i u, ⟪p, q⟫_ℝ ≤ 0) : False := by
  have hz := (two_active_cones_gradient_support k j s t p hkj hk hj).2 i hik hij
  exact active_cone_coordinate_ne_zero i u hp hi hz

end ParetoPeeling.HigherDim
