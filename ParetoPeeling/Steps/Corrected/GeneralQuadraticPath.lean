import ParetoPeeling.Steps.Corrected.GeneralMovingWitness

/-! # Quadratically perturbed contact paths -/

open Set Filter
open scoped Pointwise Topology InnerProductSpace

namespace ParetoPeeling

/-- A quadratic transverse perturbation does not change the first-order
decrease along a direction of negative derivative. -/
theorem eventually_lt_on_quadratic_path {b : Plane → ℝ} {y e f : Plane}
    (hb : DifferentiableAt ℝ b y) (he : ⟪gradient b y, e⟫_ℝ < 0) :
    ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), b (y + t • e - (t ^ 2) • f) < b y := by
  have hp : HasDerivAt (fun t : ℝ => y + t • e - (t ^ 2) • f) e 0 := by
    have h1 := ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add y
    have h2 := ((hasDerivAt_id (0 : ℝ)).pow 2).smul_const f
    change HasDerivAt ((fun t : ℝ => y + t • e) - fun t => (t ^ 2) • f) e 0
    simpa using h1.sub h2
  have hd : HasDerivAt (fun t : ℝ => b (y + t • e - (t ^ 2) • f))
      ⟪gradient b y, e⟫_ℝ 0 := by
    have hh : HasFDerivAt b (InnerProductSpace.toDual ℝ Plane (gradient b y))
        (y + (0 : ℝ) • e - ((0 : ℝ) ^ 2) • f) := by
      simpa using hb.hasGradientAt.hasFDerivAt
    simpa [Function.comp_def, InnerProductSpace.toDual_apply_apply] using hh.comp_hasDerivAt 0 hp
  have hlim := hd.tendsto_slope_zero_right
  filter_upwards [hlim.eventually (gt_mem_nhds he), self_mem_nhdsWithin] with t ht htpos
  norm_num only [zero_add, zero_smul, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    sub_zero, add_zero, smul_eq_mul] at ht
  have htpos' : (0 : ℝ) < t := htpos
  by_contra hneg
  rw [not_lt] at hneg
  nlinarith [inv_pos.2 htpos']

/-- A differentiable finite-witness function that decreases on both
generators strictly decreases throughout the closed flat cone, including its
two boundary rays. -/
theorem HasFiniteWitnessProperty.strict_flatCone_drop {φ : PlanarNorm} {p y : Plane}
    {b : Plane → ℝ} (hfw : HasFiniteWitnessProperty φ b) (hp : p ∈ φ.cornerSet)
    (hb : DifferentiableAt ℝ b y)
    (hw : ⟪gradient b y, φ.flatW p⟫_ℝ < 0)
    (hv : ⟪gradient b y, φ.flatV p⟫_ℝ < 0)
    {q : Plane} (hq : q ∈ φ.flatCone p) (hq0 : q ≠ 0) : b (y + q) < b y := by
  by_contra hh
  have hz : b y ≤ b (y + q) := le_of_not_gt hh
  let w := φ.flatW p
  let v := φ.flatV p
  have hk : 0 < cross w v := ConeReduction.cross_flatW_flatV_pos hp
  have hqc : cross v q ≤ 0 ∧ 0 ≤ cross w q := by
    simpa [w, v, φ.flatCone_eq_setOf_cross hp] using hq
  have hcase : cross v q < 0 ∨ 0 < cross w q := by
    by_contra h
    push Not at h
    have h1 : cross v q = 0 := le_antisymm hqc.1 h.1
    have h2 : cross w q = 0 := le_antisymm h.2 hqc.2
    have he := cross_smul_eq w v q
    rw [h1, h2, zero_smul, zero_smul, sub_zero] at he
    exact hq0 ((smul_eq_zero.mp he).resolve_left (ne_of_gt hk))
  rcases hcase with hcase | hcase
  · let path : ℝ → Plane := fun t => y + t • w - t ^ 2 • v
    have hpath : Tendsto path (𝓝[>] (0 : ℝ)) (𝓝 y) := by
      have hc : Continuous path := by dsimp [path]; fun_prop
      simpa [path] using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left
        (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 (0 : ℝ))
    have hlow : ∀ᶠ t in 𝓝[>] (0 : ℝ), b (path t) < b y :=
      eventually_lt_on_quadratic_path hb hw
    have hlim : Tendsto (fun t : ℝ => cross v q + t * cross w v)
        (𝓝[>] (0 : ℝ)) (𝓝 (cross v q)) := by
      have hc : Continuous (fun t : ℝ => cross v q + t * cross w v) := by fun_prop
      simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left
        (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 (0 : ℝ))
    have hcone : ∀ᶠ t in 𝓝[>] (0 : ℝ),
        y + q ∈ path t +ᵥ interior (φ.flatCone p) := by
      filter_upwards [hlim.eventually (gt_mem_nhds hcase), self_mem_nhdsWithin] with t ht htpos
      rw [mem_vadd_set_iff_sub_mem]
      apply ConeReduction.mem_interior_flatCone_of_cross hp
      · have he : cross v (y + q - path t) = cross v q + t * cross w v := by
          dsimp [path]; simp only [cross, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
        rw [he]; exact ht
      · have he : cross w (y + q - path t) = cross w q + t ^ 2 * cross w v := by
          dsimp [path]; simp only [cross, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
        rw [he]; have htpos' : 0 < t := htpos
        nlinarith [mul_pos (sq_pos_of_pos htpos') hk, hqc.2]
    exact hfw.no_approaching_fourth_witness hp hb hw hv hz hpath hlow hcone
  · let path : ℝ → Plane := fun t => y + t • v - t ^ 2 • w
    have hpath : Tendsto path (𝓝[>] (0 : ℝ)) (𝓝 y) := by
      have hc : Continuous path := by dsimp [path]; fun_prop
      simpa [path] using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left
        (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 (0 : ℝ))
    have hlow : ∀ᶠ t in 𝓝[>] (0 : ℝ), b (path t) < b y :=
      eventually_lt_on_quadratic_path hb hv
    have hlim : Tendsto (fun t : ℝ => cross w q - t * cross w v)
        (𝓝[>] (0 : ℝ)) (𝓝 (cross w q)) := by
      have hc : Continuous (fun t : ℝ => cross w q - t * cross w v) := by fun_prop
      simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left
        (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 (0 : ℝ))
    have hcone : ∀ᶠ t in 𝓝[>] (0 : ℝ),
        y + q ∈ path t +ᵥ interior (φ.flatCone p) := by
      filter_upwards [hlim.eventually (lt_mem_nhds hcase), self_mem_nhdsWithin] with t ht htpos
      rw [mem_vadd_set_iff_sub_mem]
      apply ConeReduction.mem_interior_flatCone_of_cross hp
      · have he : cross v (y + q - path t) = cross v q - t ^ 2 * cross w v := by
          dsimp [path]; simp only [cross, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
        rw [he]; have htpos' : 0 < t := htpos; nlinarith [sq_pos_of_pos htpos']
      · have he : cross w (y + q - path t) = cross w q - t * cross w v := by
          dsimp [path]; simp only [cross, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
        rw [he]; exact ht
    exact hfw.no_approaching_fourth_witness hp hb hw hv hz hpath hlow hcone

end ParetoPeeling
