import ParetoPeeling.Steps.Sec2.Cor21
import ParetoPeeling.Proofs.Sec2.Durier
import ParetoPeeling.Proofs.Sec2.Duality

/-! # Segment property for one pair of flat cones

Interiors of finite peels contain segments directed along either of the two flat cones.
The convex-hull condition in Corollary 2.1 remains necessary for nonpolyhedral norms.
-/

open Set
open scoped Pointwise

namespace ParetoPeeling

/-- A segment directed along the flat cone stays in the interior of the Pareto hull. -/
theorem onePair_interior_hull_segment {φ : PlanarNorm} {p : Plane}
    (hp : p ∈ φ.cornerSet) (hpair : φ.cornerSet = {p, -p})
    {A : Set Plane} (hA : A.Finite) {x y : Plane}
    (hx : x ∈ interior (paretoHull φ A)) (hy : y ∈ interior (paretoHull φ A))
    (hxy : y - x ∈ φ.flatCone p) : segment ℝ x y ⊆ interior (paretoHull φ A) := by
  have hc : Cor21Stmt := cor21_of_thm21 thm21 prop23
  have hx' := (hc φ A hA.isCompact x).1 hx
  have hy' := (hc φ A hA.isCompact y).1 hy
  intro z hz
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hz
  have hzx : (a • x + b • y) - x = b • (y - x) := by
    rw [smul_sub]
    have ha' : a = 1 - b := by linarith
    rw [ha', sub_smul, one_smul]
    abel
  have hyz : y - (a • x + b • y) = a • (y - x) := by
    rw [smul_sub]
    have hb' : b = 1 - a := by linarith
    rw [hb', sub_smul, one_smul]
    abel
  have hQ := isConvexCone_flatCone φ p
  have hzxQ : (a • x + b • y) - x ∈ φ.flatCone p := by
    rw [hzx]; exact hQ.2.2 b hb _ hxy
  have hyzQ : y - (a • x + b • y) ∈ φ.flatCone p := by
    rw [hyz]; exact hQ.2.2 a ha _ hxy
  apply (hc φ A hA.isCompact _).2
  constructor
  · intro q hq
    rw [hpair, Set.mem_insert_iff, Set.mem_singleton_iff] at hq
    rcases hq with hq | hq
    · subst q
      obtain ⟨w, hwA, hw⟩ := Set.nonempty_iff_ne_empty.mpr (hy'.1 p hp)
      refine Set.nonempty_iff_ne_empty.mp ⟨w, hwA, ?_⟩
      rw [mem_vadd_set_iff_sub_mem] at hw ⊢
      have hw' := hQ.add_mem_interior hyzQ hw
      convert hw' using 1; abel
    · subst q
      have hnp : -p ∈ φ.cornerSet := PlanarNorm.neg_mem_cornerSet_iff.mpr hp
      obtain ⟨w, hwA, hw⟩ := Set.nonempty_iff_ne_empty.mpr (hx'.1 (-p) hnp)
      refine Set.nonempty_iff_ne_empty.mp ⟨w, hwA, ?_⟩
      rw [mem_vadd_set_iff_sub_mem] at hw ⊢
      have hneg : x - (a • x + b • y) ∈ φ.flatCone (-p) := by
        rw [PlanarNorm.flatCone_neg]
        change -(x - (a • x + b • y)) ∈ φ.flatCone p
        simpa only [neg_sub] using hzxQ
      have hw' := (isConvexCone_flatCone φ (-p)).add_mem_interior hneg hw
      convert hw' using 1; abel
  · exact (convex_convexHull ℝ A).interior hx'.2 hy'.2 ha hb hab

/-- The interior of every finite peel contains any segment directed along either flat cone. -/
theorem onePair_interior_peel_segment {φ : PlanarNorm} {p : Plane}
    (hp : p ∈ φ.cornerSet) (hpair : φ.cornerSet = {p, -p})
    {A : Set Plane} (hA : A.Finite) (k : ℕ) {x y : Plane}
    (hx : x ∈ interior (peel φ A k)) (hy : y ∈ interior (peel φ A k))
    (hxy : y - x ∈ φ.flatCone p ∪ -φ.flatCone p) :
    segment ℝ x y ⊆ interior (peel φ A k) := by
  cases k with
  | zero => simp
  | succ k =>
    rw [peel_succ] at hx hy ⊢
    rcases hxy with hxy | hxy
    · exact onePair_interior_hull_segment hp hpair (hA.subset inter_subset_left) hx hy hxy
    · rw [segment_symm]
      apply onePair_interior_hull_segment hp hpair (hA.subset inter_subset_left) hy hx
      change -(y - x) ∈ φ.flatCone p at hxy
      simpa only [neg_sub] using hxy

/-- Along either flat cone the height is at least the smaller endpoint height. -/
theorem onePair_height_segment {φ : PlanarNorm} {p : Plane}
    (hp : p ∈ φ.cornerSet) (hpair : φ.cornerSet = {p, -p})
    {A : Set Plane} (hA : A.Finite) {x y z : Plane}
    (hxy : y - x ∈ φ.flatCone p ∪ -φ.flatCone p) (hz : z ∈ segment ℝ x y) :
    min (height φ A x) (height φ A y) ≤ height φ A z := by
  let k := min (height φ A x).toNat (height φ A y).toNat
  have hk : (k : ℕ∞) = min (height φ A x) (height φ A y) := by
    by_cases h : (height φ A x).toNat ≤ (height φ A y).toNat
    · have h' : height φ A x ≤ height φ A y := by
        rw [← natCast_toNat_height hA x, ← natCast_toNat_height hA y]
        exact_mod_cast h
      simp only [k, min_eq_left h, min_eq_left h', natCast_toNat_height hA]
    · have h' : (height φ A y).toNat ≤ (height φ A x).toNat := le_of_not_ge h
      have h'' : height φ A y ≤ height φ A x := by
        rw [← natCast_toNat_height hA x, ← natCast_toNat_height hA y]
        exact_mod_cast h'
      simp only [k, min_eq_right h', min_eq_right h'', natCast_toNat_height hA]
  by_cases hk0 : k = 0
  · rw [← hk, hk0]; simp
  · have hkpos : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
    have hx : x ∈ interior (peel φ A k) :=
      (mem_interior_peel_iff_le_height A x hkpos).2 (hk ▸ min_le_left _ _)
    have hy : y ∈ interior (peel φ A k) :=
      (mem_interior_peel_iff_le_height A y hkpos).2 (hk ▸ min_le_right _ _)
    rw [← hk]
    exact (mem_interior_peel_iff_le_height A z hkpos).1
      (onePair_interior_peel_segment hp hpair hA k hx hy hxy hz)

end ParetoPeeling
