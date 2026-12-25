import ParetoPeeling.Steps.Corrected.OnePairSegment

/-! # Same-cloud localization for one opposite pair of flat cones

The segment inequality is applied to both endpoints at the same index. This is the
deterministic mechanism that excludes remote high points in the subsolution argument.
-/

open Set
open scoped Pointwise InnerProductSpace

namespace ParetoPeeling

/-- The finite-cloud segment inequality for the real-valued height. -/
theorem onePair_heightReal_segment {φ : PlanarNorm} {p : Plane}
    (hp : p ∈ φ.cornerSet) (hpair : φ.cornerSet = {p, -p})
    {A : Set Plane} (hA : A.Finite) {x y z : Plane}
    (hxy : y - x ∈ φ.flatCone p ∪ -φ.flatCone p) (hz : z ∈ segment ℝ x y) :
    min (heightReal φ A x) (heightReal φ A y) ≤ heightReal φ A z := by
  have hh := onePair_height_segment hp hpair hA hxy hz
  have hn : min (height φ A x).toNat (height φ A y).toNat ≤ (height φ A z).toNat := by
    by_cases h : (height φ A x).toNat ≤ (height φ A y).toNat
    · have h' : height φ A x ≤ height φ A y := by
        rw [← natCast_toNat_height hA x, ← natCast_toNat_height hA y]
        exact_mod_cast h
      rw [min_eq_left h', ← natCast_toNat_height hA x, ← natCast_toNat_height hA z] at hh
      rw [min_eq_left h]
      exact_mod_cast hh
    · have h' : (height φ A y).toNat ≤ (height φ A x).toNat := le_of_not_ge h
      have h'' : height φ A y ≤ height φ A x := by
        rw [← natCast_toNat_height hA x, ← natCast_toNat_height hA y]
        exact_mod_cast h'
      rw [min_eq_right h'', ← natCast_toNat_height hA y, ← natCast_toNat_height hA z] at hh
      rw [min_eq_right h']
      exact_mod_cast hh
  change min ((height φ A x).toNat : ℝ) ((height φ A y).toNat : ℝ) ≤ ((height φ A z).toNat : ℝ)
  rw [← Nat.cast_min]
  exact_mod_cast hn

/-- Rescaling preserves the segment inequality, including at index zero. -/
theorem onePair_rescaledHeight_segment {φ : PlanarNorm} {p : Plane}
    (hp : p ∈ φ.cornerSet) (hpair : φ.cornerSet = {p, -p})
    {A : Set Plane} (hA : A.Finite) (n : ℕ) {x y z : Plane}
    (hxy : y - x ∈ φ.flatCone p ∪ -φ.flatCone p) (hz : z ∈ segment ℝ x y) :
    min (rescaledHeight φ n A x) (rescaledHeight φ n A y) ≤ rescaledHeight φ n A z := by
  simp only [rescaledHeight, ← mul_min_of_nonneg _ _
    (Real.rpow_nonneg (Nat.cast_nonneg n) _)]
  exact mul_le_mul_of_nonneg_left (onePair_heightReal_segment hp hpair hA hxy hz)
    (Real.rpow_nonneg (Nat.cast_nonneg n) _)

/-- For the rescaled heights, a low sphere along the segment excludes a remote high point. -/
theorem onePair_remote_rescaledHeight_lt {φ : PlanarNorm} {p : Plane}
    (hp : p ∈ φ.cornerSet) (hpair : φ.cornerSet = {p, -p})
    {A : Set Plane} (hA : A.Finite) (n : ℕ) {x y : Plane} {r m : ℝ}
    (hr : 0 < r) (hxy : y - x ∈ φ.flatCone p ∪ -φ.flatCone p)
    (hfar : r ≤ ‖y - x‖) (hx : m ≤ rescaledHeight φ n A x)
    (hlow : ∀ z ∈ segment ℝ x y, ‖z - x‖ = r → rescaledHeight φ n A z < m) :
    rescaledHeight φ n A y < m := by
  let t : ℝ := r / ‖y - x‖
  have hnorm : 0 < ‖y - x‖ := lt_of_lt_of_le hr hfar
  have ht : t ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg hr.le hnorm.le, (div_le_one hnorm).2 hfar⟩
  let z := AffineMap.lineMap x y t
  have hz : z ∈ segment ℝ x y := lineMap_mem_segment ℝ x y ht
  have hzr : ‖z - x‖ = r := by
    dsimp [z]
    rw [AffineMap.lineMap_apply_module]
    have heq : (1 - t) • x + t • y - x = t • (y - x) := by
      rw [sub_smul, one_smul, smul_sub]
      abel
    rw [heq, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
    dsimp [t]
    exact div_mul_cancel₀ r (ne_of_gt hnorm)
  have hh := onePair_rescaledHeight_segment hp hpair hA n hxy hz
  have hzlow := hlow z hz hzr
  by_contra hy
  have : m ≤ min (rescaledHeight φ n A x) (rescaledHeight φ n A y) := le_min hx (le_of_not_gt hy)
  linarith

/-- A low backward-cone slice excludes all high sampled or unsampled queries beyond it. -/
theorem onePair_remote_backward_lt {φ : PlanarNorm} {p : Plane}
    (hp : p ∈ φ.cornerSet) (hpair : φ.cornerSet = {p, -p})
    {A : Set Plane} (hA : A.Finite) (n : ℕ) {x y : Plane} {r m : ℝ}
    (hr : 0 < r) (hback : x - y ∈ φ.flatCone p) (hfar : r ≤ ‖y - x‖)
    (hx : m ≤ rescaledHeight φ n A x)
    (hlow : ∀ z, x - z ∈ φ.flatCone p → ‖z - x‖ = r → rescaledHeight φ n A z < m) :
    rescaledHeight φ n A y < m := by
  refine onePair_remote_rescaledHeight_lt hp hpair hA n hr ?_ hfar hx ?_
  · right
    change -(y - x) ∈ φ.flatCone p
    simpa only [neg_sub] using hback
  · intro z hz hzr
    apply hlow z ?_ hzr
    obtain ⟨a, b, ha, hb, hab, rfl⟩ := hz
    have heq : x - (a • x + b • y) = b • (x - y) := by
      rw [smul_sub]
      have ha' : a = 1 - b := by linarith
      rw [ha', sub_smul, one_smul]
      abel
    rw [heq]
    exact (isConvexCone_flatCone φ p).2.2 b hb _ hback

/-- A local affine upper estimate with positive cone slope excludes remote high points.
The estimate is evaluated at the same cloud and index as the recovering query. -/
theorem onePair_remote_lt_of_affine_bound {φ : PlanarNorm} {p : Plane}
    (hp : p ∈ φ.cornerSet) (hpair : φ.cornerSet = {p, -p})
    {A : Set Plane} (hA : A.Finite) (n : ℕ) {x y ξ : Plane} {r m μ ε : ℝ}
    (hr : 0 < r) (hε : ε < μ * r / 2)
    (hcoercive : ∀ q ∈ φ.flatCone p, μ * ‖q‖ ≤ ⟪ξ, q⟫_ℝ)
    (hback : x - y ∈ φ.flatCone p) (hfar : r ≤ ‖y - x‖)
    (hx : m - μ * r / 2 ≤ rescaledHeight φ n A x)
    (hupper : ∀ z, x - z ∈ φ.flatCone p → ‖z - x‖ = r →
      rescaledHeight φ n A z ≤ m + ⟪ξ, z - x⟫_ℝ + ε) :
    rescaledHeight φ n A y < m - μ * r / 2 := by
  refine onePair_remote_backward_lt hp hpair hA n hr hback hfar hx ?_
  intro z hz hzr
  have hc := hcoercive (x - z) hz
  have hu := hupper z hz hzr
  have hn : ‖x - z‖ = r := by rw [norm_sub_rev, hzr]
  rw [hn] at hc
  rw [inner_sub_right] at hc hu
  linarith

/-- A local affine estimate at the contact point excludes remote high points behind a
nearby recovering query. The error budget is fixed before selecting the query. -/
theorem onePair_remote_lt_of_contact_bound {φ : PlanarNorm} {p : Plane}
    (hp : p ∈ φ.cornerSet) (hpair : φ.cornerSet = {p, -p})
    {A : Set Plane} (hA : A.Finite) (n : ℕ) {x₀ x y ξ : Plane} {r m μ : ℝ}
    (hr : 0 < r) (hμ : 0 < μ)
    (hcoercive : ∀ q ∈ φ.flatCone p, μ * ‖q‖ ≤ ⟪ξ, q⟫_ℝ)
    (hnear : ‖x - x₀‖ ≤ r) (hgrad : ⟪ξ, x - x₀⟫_ℝ ≤ μ * r / 8)
    (hback : x - y ∈ φ.flatCone p) (hfar : r ≤ ‖y - x‖)
    (hx : m - μ * r / 2 ≤ rescaledHeight φ n A x)
    (hupper : ∀ z, ‖z - x₀‖ ≤ 2 * r → rescaledHeight φ n A z ≤
      m + ⟪ξ, z - x₀⟫_ℝ + μ / 16 * ‖z - x₀‖ + μ * r / 8) :
    rescaledHeight φ n A y < m - μ * r / 2 := by
  have hmr : 0 < μ * r := mul_pos hμ hr
  refine onePair_remote_lt_of_affine_bound hp hpair hA n hr (ε := 3 * μ * r / 8)
    (by linarith) hcoercive hback hfar hx ?_
  intro z _ hzr
  have hzdist : ‖z - x₀‖ ≤ 2 * r := by
    have ht : ‖z - x₀‖ ≤ ‖z - x‖ + ‖x - x₀‖ := by
      have heq : z - x₀ = (z - x) + (x - x₀) := by abel
      rw [heq]
      exact norm_add_le _ _
    linarith
  have hu := hupper z hzdist
  have hterm : μ / 16 * ‖z - x₀‖ ≤ μ / 16 * (2 * r) :=
    mul_le_mul_of_nonneg_left hzdist (by positivity)
  rw [inner_sub_right] at hu hgrad ⊢
  linarith

end ParetoPeeling
