import ParetoPeeling.Proofs.Sec4.Geometry

/-! # Approximating a moving vertex by an interior cone -/

open Filter Set
open scoped Pointwise Topology

namespace ParetoPeeling

/-- Any sequence converging to `x` is eventually in the outward cone based at
`x - t • (w + v)`, for every positive `t`. -/
theorem eventually_mem_shifted_flatCone {φ : PlanarNorm} {p : Plane}
    (hp : p ∈ φ.cornerSet) {x : Plane} {y : ℕ → Plane}
    (hy : Tendsto y atTop (𝓝 x)) {t : ℝ} (ht : 0 < t) :
    ∀ᶠ n in atTop, y n ∈ (x - t • (φ.flatW p + φ.flatV p)) +ᵥ φ.flatCone p := by
  have hzero : (0 : Plane) ∈ φ.flatCone p := (isConvexCone_flatCone φ p).2.1
  have hint := add_smul_mem_interior_flatCone φ hp hzero ht
  have hx : x ∈ (x - t • (φ.flatW p + φ.flatV p)) +ᵥ interior (φ.flatCone p) := by
    rw [mem_vadd_set_iff_sub_mem]
    simpa using hint
  have hn := (isOpen_interior.vadd (x - t • (φ.flatW p + φ.flatV p))).mem_nhds hx
  filter_upwards [hy.eventually hn] with n hn
  change y n ∈ (x - t • (φ.flatW p + φ.flatV p)) +ᵥ interior (φ.flatCone p) at hn
  rw [mem_vadd_set_iff_sub_mem] at hn ⊢
  exact interior_subset hn

end ParetoPeeling
