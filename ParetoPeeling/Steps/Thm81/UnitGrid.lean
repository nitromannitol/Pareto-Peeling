import ParetoPeeling.Steps.Thm81.GridChainBound

/-! Uniform half-open grid of the unit cube. -/

open Set MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace ParetoPeeling.HigherDim

/-- The half-open unit cube in Euclidean coordinates. -/
def unitGridCube (d : ℕ) : Set (Space d) := {x | ∀ j, x j ∈ Ico (0 : ℝ) 1}

/-- The half-open cell with the given coordinate indices. -/
def unitGridCell {d n : ℕ} (a : Fin d → Fin (n + 1)) : Set (Space d) :=
  {x | ∀ j, x j ∈ Ico ((a j : ℝ) / (n + 1)) (((a j : ℝ) + 1) / (n + 1))}

/-- A total cell label: clipping only affects points outside the unit cube. -/
noncomputable def unitGridLabel {d : ℕ} (n : ℕ) (x : Space d) : Fin d → Fin (n + 1) :=
  fun j => ⟨min ⌊(n + 1 : ℝ) * x j⌋₊ n, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩

/-- Each grid cell is measurable. -/
theorem measurableSet_unitGridCell {d n : ℕ} (a : Fin d → Fin (n + 1)) :
    MeasurableSet (unitGridCell a) := by
  simp only [unitGridCell, setOf_forall]
  exact MeasurableSet.iInter fun j => measurableSet_Ico.preimage (PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) j).measurable

/-- Grid cells are exactly the level sets of the unclipped scaled floor. -/
theorem mem_unitGridCell_iff {d n : ℕ} (a : Fin d → Fin (n + 1)) (x : Space d) (hx : ∀ j, 0 ≤ x j) :
    x ∈ unitGridCell a ↔ ∀ j, ⌊(n + 1 : ℝ) * x j⌋₊ = (a j : ℕ) := by
  have hn : (0 : ℝ) < n + 1 := by positivity
  simp only [unitGridCell, mem_setOf_eq, mem_Ico]
  constructor
  · intro h j
    have h1 := (h j).1
    have h2 := (h j).2
    have hn0 : 0 ≤ (n + 1 : ℝ) * x j := by
      have ha : (0 : ℝ) ≤ (a j : ℕ) := Nat.cast_nonneg _
      rw [div_le_iff₀ hn] at h1
      nlinarith
    rw [Nat.floor_eq_iff hn0]
    constructor
    · rw [div_le_iff₀ hn] at h1
      nlinarith
    · rw [lt_div_iff₀ hn] at h2
      nlinarith
  · intro h j
    have hn0 : (0 : ℝ) ≤ (n + 1) * x j := mul_nonneg hn.le (hx j)
    have hf := (Nat.floor_eq_iff hn0).mp (h j)
    constructor
    · rw [div_le_iff₀ hn]; nlinarith [hf.1]
    · rw [lt_div_iff₀ hn]; nlinarith [hf.2]

/-- A point in the unit cube belongs to its labelled cell. -/
theorem mem_unitGridCell_label {d : ℕ} (n : ℕ) {x : Space d}
    (hx : x ∈ unitGridCube d) : x ∈ unitGridCell (unitGridLabel n x) := by
  have hn : (0 : ℝ) < n + 1 := by positivity
  have hx0 : ∀ j, 0 ≤ x j := fun j => (hx j).1
  rw [mem_unitGridCell_iff _ _ hx0]
  intro j
  have hlt : ⌊(n + 1 : ℝ) * x j⌋₊ < n + 1 := by
    apply (Nat.floor_lt (mul_nonneg hn.le (hx0 j))).2
    have hx1 := (hx j).2
    push_cast
    nlinarith
  change ⌊(n + 1 : ℝ) * x j⌋₊ = min ⌊(n + 1 : ℝ) * x j⌋₊ n
  exact (Nat.min_eq_left (Nat.le_of_lt_succ hlt)).symm

/-- Labels preserve coordinatewise order. -/
theorem unitGridLabel_mono {d : ℕ} (n : ℕ) (x y : Space d)
    (hxy : ∀ j, x j ≤ y j) : ∀ j, unitGridLabel n x j ≤ unitGridLabel n y j := by
  intro j
  change min ⌊(n + 1 : ℝ) * x j⌋₊ n ≤ min ⌊(n + 1 : ℝ) * y j⌋₊ n
  exact min_le_min_right _ (Nat.floor_le_floor (mul_le_mul_of_nonneg_left (hxy j) (by positivity)))

/-- Different grid cells are disjoint. -/
theorem pairwise_disjoint_unitGridCell {d n : ℕ} :
    Pairwise (Function.onFun Disjoint (unitGridCell (d := d) (n := n))) := by
  intro a b hab
  apply Set.disjoint_left.mpr
  intro x hxa hxb
  have hnonneg : ∀ j, 0 ≤ x j := by
    intro j
    have h := (hxa j).1
    have ha : (0 : ℝ) ≤ (a j : ℕ) := Nat.cast_nonneg _
    exact (div_nonneg ha (by positivity)).trans h
  have ha := (mem_unitGridCell_iff a x hnonneg).mp hxa
  have hb := (mem_unitGridCell_iff b x hnonneg).mp hxb
  apply hab
  funext j
  exact Fin.ext ((ha j).symm.trans (hb j))

/-- Every unit-grid cell has volume equal to the mesh width to the dimension. -/
theorem volume_unitGridCell {d n : ℕ} (a : Fin d → Fin (n + 1)) :
    volume (unitGridCell a) = ENNReal.ofReal ((n + 1 : ℝ)⁻¹) ^ d := by
  let S : Set (Fin d → ℝ) := Set.univ.pi (fun j =>
    Ico ((a j : ℝ) / (n + 1)) (((a j : ℝ) + 1) / (n + 1)))
  have hs : MeasurableSet S := MeasurableSet.univ_pi fun _ => measurableSet_Ico
  have hpre : unitGridCell a = WithLp.ofLp ⁻¹' S := by
    ext x
    simp [unitGridCell, S]
  rw [hpre, (PiLp.volume_preserving_ofLp (Fin d)).measure_preimage hs.nullMeasurableSet]
  rw [show S = Set.univ.pi (fun j => Ico ((a j : ℝ) / (n + 1))
    (((a j : ℝ) + 1) / (n + 1))) from rfl, volume_pi_pi]
  have hn : (n + 1 : ℝ) ≠ 0 := by positivity
  simp only [Real.volume_Ico]
  have heq : ∀ j : Fin d, ((a j : ℝ) + 1) / (n + 1) - (a j : ℝ) / (n + 1) = (n + 1 : ℝ)⁻¹ := by
    intro j
    field_simp
    ring
  simp [heq]

end ParetoPeeling.HigherDim
