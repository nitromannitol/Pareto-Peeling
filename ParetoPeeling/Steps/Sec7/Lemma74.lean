import ParetoPeeling.Statements.Section7
import ParetoPeeling.Statements.Section6
import ParetoPeeling.Infra.ParetoHull
import ParetoPeeling.Infra.NormGeometry

/-! # Steps of the proof of Lemma 7.4 (box growth)

Division into steps of the proof of Lemma 7.4 (`lemma:box-growth`).

**Geometry**: if `Q_p = [0, ∞)²` for `p ∈ 𝒩*`, then `𝒬_p = (-∞, 0] × [0, ∞)`
(`PlanarNorm.facetCone_eq_of_flatCone_eq_upperRightQuadrant`), so the four cones `± int(Q_p)`, `± int(𝒬_p)` of
Lemma 6.2 (ii) are the four open quadrants.

**Deterministic steps** (Step 2, "in view of Lemma 6.2 and dynamic programming"): the height
function `u_A` of a finite set `A` in the *height-value form* of Lemma 6.2 (ii):
* `Lemma74ConePeelStep`: four points of `A` in the four cones `x ± int(Q_p)`, `x ± int(𝒬_p)`, all of height
  `≥ k`, force `u_A(x) ≥ k + 1` (Lemma 6.2 (ii) applied to `A ∩ int(E_k(A))`);
* `Lemma74ConeMonotoneStep`: four arbitrary points in the four cones, all of height `≥ k`, force `u_A(x) ≥ k`
  (needed for the base of the induction, since the points `y^{±,±}` of Lemma 7.4 need not lie in `A`).

**The cells** (Step 1, modified): for a side `h > 0` and a level `ℓ ∈ ℕ`, the four corner cells
`boxGrowthCell x₀ h ℓ c` (`c : Fin 4`) are closed squares of side `h/2` with
`σ_i (z_i - x₀_i) ∈ [(ℓ+1) h, (ℓ+1) h + h/2]` for the signs `σ = cornerSign c` of the four quadrants. A level is
good if its four cells meet `A` (the paper's `A_ℓ = 1`). `boxGrowth_chain` is the induction of Step 2: the number
of good levels below `m` is a lower bound for `u_A(x₀) - min u_A(y^{±,±})`.

**Deviation from the printed proof.** The paper uses cells of side `n^{-1/2}`, compares the indicators `A_ℓ` to
i.i.d. Bernoulli variables (Proposition 7.2) and applies the strong law of large numbers to a triangular array
(a gap of the printed proof). Here the cells have side `h_n/2` with `h_n = L(f(x₀)) n^{-1/2}`,
`L(t) = √(24/t)`, so each cell is empty with probability at most `e^{-3} < 1/8`; the number of bad levels is at
most the number `Z` of empty cells among the `4m` independent cells; Hoeffding's inequality bounds
`P(Z ≥ 3m/4) ≤ exp(-m/32)`, summable since `m ≍ a √n`, and the Borel-Cantelli lemma gives an event of probability
one for all rational `(x₀, a)` at once (`Lemma74CellCountStep`). This needs no grouping of independent counts.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped InnerProductSpace Pointwise ENNReal

universe u

namespace ParetoPeeling

/-- The coordinate functions of `ℝ²` are continuous. -/
lemma continuous_coord (i : Fin 2) : Continuous fun x : Plane => x i :=
  (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) i).continuous

namespace PlanarNorm

variable {φ : PlanarNorm} {p : Plane}

/-- If `Q_p = [0, ∞)²` for `p ∈ 𝒩*`, then `𝒬_p = (-∞, 0] × [0, ∞)`
("by our convention that `w_p × v_p > 0`"): `w_p = e₁`, `v_p = e₂`, `𝒬_p = cone{v_p, -w_p}`. -/
theorem facetCone_eq_of_flatCone_eq_upperRightQuadrant (hp : p ∈ φ.cornerSet)
    (hQ : φ.flatCone p = upperRightQuadrant) :
    φ.facetCone p = {x | x 0 ≤ 0 ∧ 0 ≤ x 1} := by
  have hb := isFlatConeBasis_flatW_flatV hp
  have hflat := flatCone_eq_setOf_cross hp
  have hw : φ.flatW p ∈ φ.flatCone p := ⟨1, 0, zero_le_one, le_rfl, by simp⟩
  have hv : φ.flatV p ∈ φ.flatCone p := ⟨0, 1, le_rfl, zero_le_one, by simp⟩
  have he1 : pt 1 0 ∈ φ.flatCone p := by rw [hQ]; simp [upperRightQuadrant]
  have he2 : pt 0 1 ∈ φ.flatCone p := by rw [hQ]; simp [upperRightQuadrant]
  rw [hQ] at hw hv
  rw [hflat] at he1 he2
  simp only [upperRightQuadrant, Set.mem_setOf_eq] at hw hv
  simp only [Set.mem_setOf_eq, cross, pt_zero, pt_one] at he1 he2
  have hcross := hb.2.2.1
  simp only [cross] at hcross
  have hw1 : φ.flatW p 1 = 0 := by linarith [he1.2, hw.2]
  have hv0 : φ.flatV p 0 = 0 := by linarith [he2.1, hv.1]
  rw [hw1, hv0, mul_zero, sub_zero] at hcross
  have hw0 : 0 < φ.flatW p 0 := lt_of_le_of_ne hw.1 fun h => by rw [← h, zero_mul] at hcross; exact lt_irrefl 0 hcross
  have hv1 : 0 < φ.flatV p 1 := lt_of_le_of_ne hv.2 fun h => by rw [← h, mul_zero] at hcross; exact lt_irrefl 0 hcross
  rw [facetCone_eq_setOf_cross hp]
  ext x
  simp only [cross, Set.mem_setOf_eq, hw1, hv0, zero_mul, zero_sub, sub_zero]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by nlinarith, by nlinarith⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by nlinarith, by nlinarith⟩

section Quadrant

variable (hp : p ∈ φ.cornerSet) (hQ : φ.flatCone p = upperRightQuadrant)
include hp hQ

omit hp in
/-- With `Q_p = [0, ∞)²`: `y ∈ x + int(Q_p)` when `y - x` lies in the open first quadrant. -/
theorem mem_vadd_interior_flatCone_of_lt {x y : Plane} (h0 : x 0 < y 0) (h1 : x 1 < y 1) :
    y ∈ x +ᵥ interior (φ.flatCone p) := by
  rw [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add]
  refine interior_maximal (t := {z : Plane | 0 < z 0 ∧ 0 < z 1}) ?_
    ((isOpen_lt continuous_const (continuous_coord 0)).inter
      (isOpen_lt continuous_const (continuous_coord 1))) ?_
  · intro z hz
    rw [hQ]
    exact ⟨hz.1.le, hz.2.le⟩
  · simp only [Set.mem_setOf_eq, PiLp.add_apply, PiLp.neg_apply]
    constructor <;> linarith

omit hp in
/-- With `Q_p = [0, ∞)²`: `y ∈ x - int(Q_p)` when `y - x` lies in the open third quadrant. -/
theorem mem_vadd_neg_interior_flatCone_of_lt {x y : Plane} (h0 : y 0 < x 0) (h1 : y 1 < x 1) :
    y ∈ x +ᵥ -interior (φ.flatCone p) := by
  rw [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, Set.mem_neg]
  have := mem_vadd_interior_flatCone_of_lt hQ (x := y) (y := x) h0 h1
  rw [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add] at this
  convert this using 1
  abel

/-- With `Q_p = [0, ∞)²` (so `𝒬_p = (-∞, 0] × [0, ∞)`): `y ∈ x + int(𝒬_p)` when `y - x` lies in the open second
quadrant. -/
theorem mem_vadd_interior_facetCone_of_lt {x y : Plane} (h0 : y 0 < x 0) (h1 : x 1 < y 1) :
    y ∈ x +ᵥ interior (φ.facetCone p) := by
  rw [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add]
  refine interior_maximal (t := {z : Plane | z 0 < 0 ∧ 0 < z 1}) ?_
    ((isOpen_lt (continuous_coord 0) continuous_const).inter
      (isOpen_lt continuous_const (continuous_coord 1))) ?_
  · intro z hz
    rw [facetCone_eq_of_flatCone_eq_upperRightQuadrant hp hQ]
    exact ⟨hz.1.le, hz.2.le⟩
  · simp only [Set.mem_setOf_eq, PiLp.add_apply, PiLp.neg_apply]
    constructor <;> linarith

/-- With `Q_p = [0, ∞)²`: `y ∈ x - int(𝒬_p)` when `y - x` lies in the open fourth quadrant. -/
theorem mem_vadd_neg_interior_facetCone_of_lt {x y : Plane} (h0 : x 0 < y 0) (h1 : y 1 < x 1) :
    y ∈ x +ᵥ -interior (φ.facetCone p) := by
  rw [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, Set.mem_neg]
  have := mem_vadd_interior_facetCone_of_lt hp hQ (x := y) (y := x) h0 h1
  rw [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add] at this
  convert this using 1
  abel

omit hp in
/-- With `Q_p = [0, ∞)²`: `y ∈ x + int(Q_p)` implies `x ≤ y` coordinatewise. -/
theorem le_of_mem_vadd_interior_flatCone {x y : Plane} (h : y ∈ x +ᵥ interior (φ.flatCone p)) :
    x 0 ≤ y 0 ∧ x 1 ≤ y 1 := by
  rw [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add] at h
  have h' := interior_subset h
  rw [hQ] at h'
  simp only [upperRightQuadrant, Set.mem_setOf_eq, PiLp.add_apply, PiLp.neg_apply] at h'
  constructor <;> linarith [h'.1, h'.2]

omit hp in
/-- With `Q_p = [0, ∞)²`: `y ∈ x - int(Q_p)` implies `y ≤ x` coordinatewise. -/
theorem le_of_mem_vadd_neg_interior_flatCone {x y : Plane} (h : y ∈ x +ᵥ -interior (φ.flatCone p)) :
    y 0 ≤ x 0 ∧ y 1 ≤ x 1 := by
  rw [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, Set.mem_neg] at h
  have h' := interior_subset h
  rw [hQ] at h'
  simp only [upperRightQuadrant, Set.mem_setOf_eq, PiLp.add_apply, PiLp.neg_apply, neg_add_rev, neg_neg] at h'
  constructor <;> linarith [h'.1, h'.2]

/-- With `Q_p = [0, ∞)²`: `y ∈ x + int(𝒬_p)` implies `y₁ ≤ x₁` and `x₂ ≤ y₂`. -/
theorem le_of_mem_vadd_interior_facetCone {x y : Plane} (h : y ∈ x +ᵥ interior (φ.facetCone p)) :
    y 0 ≤ x 0 ∧ x 1 ≤ y 1 := by
  rw [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add] at h
  have h' := interior_subset h
  rw [facetCone_eq_of_flatCone_eq_upperRightQuadrant hp hQ] at h'
  simp only [Set.mem_setOf_eq, PiLp.add_apply, PiLp.neg_apply] at h'
  constructor <;> linarith [h'.1, h'.2]

/-- With `Q_p = [0, ∞)²`: `y ∈ x - int(𝒬_p)` implies `x₁ ≤ y₁` and `y₂ ≤ x₂`. -/
theorem le_of_mem_vadd_neg_interior_facetCone {x y : Plane} (h : y ∈ x +ᵥ -interior (φ.facetCone p)) :
    x 0 ≤ y 0 ∧ y 1 ≤ x 1 := by
  rw [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, Set.mem_neg] at h
  have h' := interior_subset h
  rw [facetCone_eq_of_flatCone_eq_upperRightQuadrant hp hQ] at h'
  simp only [Set.mem_setOf_eq, PiLp.add_apply, PiLp.neg_apply, neg_add_rev, neg_neg] at h'
  constructor <;> linarith [h'.1, h'.2]

end Quadrant

end PlanarNorm

/-! ### The deterministic steps (height-value form of Lemma 6.2 (ii)) -/

/-- **Step of Lemma 7.4** ("in view of Lemma 6.2 and dynamic programming"): for a finite `A`,
`p ∈ 𝒩*` and points `y₁^± ∈ (x ± int(Q_p)) ∩ A`, `y₂^± ∈ (x ± int(𝒬_p)) ∩ A`,
`u_A(x) ≥ min(u_A(y₁^±), u_A(y₂^±)) + 1`. -/
def Lemma74ConePeelStep : Prop :=
  ∀ (φ : PlanarNorm) (A : Set Plane), A.Finite → ∀ p ∈ φ.cornerSet, ∀ x y₁p y₁m y₂p y₂m : Plane,
    y₁p ∈ x +ᵥ interior (φ.flatCone p) → y₁m ∈ x +ᵥ -interior (φ.flatCone p) →
    y₂p ∈ x +ᵥ interior (φ.facetCone p) → y₂m ∈ x +ᵥ -interior (φ.facetCone p) →
    y₁p ∈ A → y₁m ∈ A → y₂p ∈ A → y₂m ∈ A →
    min (min (height φ A y₁p) (height φ A y₁m)) (min (height φ A y₂p) (height φ A y₂m)) + 1 ≤ height φ A x

/-- **Step of Lemma 7.4** (base of the induction of Step 2): for a finite `A`, `p ∈ 𝒩*` and
arbitrary points `y₁^± ∈ x ± int(Q_p)`, `y₂^± ∈ x ± int(𝒬_p)`, `u_A(x) ≥ min(u_A(y₁^±), u_A(y₂^±))`. -/
def Lemma74ConeMonotoneStep : Prop :=
  ∀ (φ : PlanarNorm) (A : Set Plane), A.Finite → ∀ p ∈ φ.cornerSet, ∀ x y₁p y₁m y₂p y₂m : Plane,
    y₁p ∈ x +ᵥ interior (φ.flatCone p) → y₁m ∈ x +ᵥ -interior (φ.flatCone p) →
    y₂p ∈ x +ᵥ interior (φ.facetCone p) → y₂m ∈ x +ᵥ -interior (φ.facetCone p) →
    min (min (height φ A y₁p) (height φ A y₁m)) (min (height φ A y₂p) (height φ A y₂m)) ≤ height φ A x

/-! ### The cells -/

/-- The signs `σ = (σ₁, σ₂)` of the four quadrants: `c = 0, 1, 2, 3` is `(+,+), (+,-), (-,+), (-,-)` (the
superscripts of `y^{±,±}`). -/
def cornerSign (c : Fin 4) (i : Fin 2) : ℝ :=
  ![![1, 1], ![1, -1], ![-1, 1], ![-1, -1]] c i

@[simp] lemma cornerSign_zero_zero : cornerSign 0 0 = 1 := rfl
@[simp] lemma cornerSign_zero_one : cornerSign 0 1 = 1 := rfl
@[simp] lemma cornerSign_one_zero : cornerSign 1 0 = 1 := rfl
@[simp] lemma cornerSign_one_one : cornerSign 1 1 = -1 := rfl
@[simp] lemma cornerSign_two_zero : cornerSign 2 0 = -1 := rfl
@[simp] lemma cornerSign_two_one : cornerSign 2 1 = 1 := rfl
@[simp] lemma cornerSign_three_zero : cornerSign 3 0 = -1 := rfl
@[simp] lemma cornerSign_three_one : cornerSign 3 1 = -1 := rfl

/-- The corner cell of level `ℓ` in the quadrant `c` around `x₀`, for the side parameter `h` (the cubes
`R_{(±ℓ, ∓ℓ)}` of Step 1, with side `h/2`): the closed square of side `h/2` centred at
`x₀ + σ ((ℓ+1) h + h/4)`, `σ = cornerSign c`; its points satisfy `σ_i (z_i - x₀_i) ∈ [(ℓ+1) h, (ℓ+1) h + h/2]`. -/
noncomputable def boxGrowthCell (x₀ : Plane) (h : ℝ) (ℓ : ℕ) (c : Fin 4) : Set Plane :=
  (x₀ + pt (cornerSign c 0 * ((ℓ + 1) * h + h / 4)) (cornerSign c 1 * ((ℓ + 1) * h + h / 4))) +ᵥ
    rect (pt (-(h / 4)) (-(h / 4))) (pt (h / 4) (h / 4))

open Classical in
/-- The good levels `ℓ < m` (the indices with `A_ℓ = 1`): the four corner cells of level `ℓ` meet
`A`. -/
noncomputable def boxGrowthGoodLevels (A : Set Plane) (x₀ : Plane) (h : ℝ) (m : ℕ) : Finset ℕ :=
  (Finset.range m).filter fun ℓ => ∀ c : Fin 4, (A ∩ boxGrowthCell x₀ h ℓ c).Nonempty

lemma cornerSign_sq (c : Fin 4) (i : Fin 2) : cornerSign c i * cornerSign c i = 1 := by
  fin_cases c <;> fin_cases i <;> norm_num [cornerSign]

lemma abs_cornerSign (c : Fin 4) (i : Fin 2) : |cornerSign c i| = 1 := by
  fin_cases c <;> fin_cases i <;> norm_num [cornerSign]

/-- The points of a corner cell: `σ_i (z_i - x₀_i) ∈ [(ℓ+1) h, (ℓ+1) h + h/2]`. -/
lemma mem_boxGrowthCell {x₀ z : Plane} {h : ℝ} {ℓ : ℕ} {c : Fin 4} (hz : z ∈ boxGrowthCell x₀ h ℓ c)
    (i : Fin 2) :
    (ℓ + 1) * h ≤ cornerSign c i * (z i - x₀ i) ∧ cornerSign c i * (z i - x₀ i) ≤ (ℓ + 1) * h + h / 2 := by
  rw [boxGrowthCell, Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add] at hz
  simp only [rect, Set.mem_setOf_eq, PiLp.add_apply, PiLp.neg_apply, pt_zero, pt_one] at hz
  obtain ⟨h0l, h0u, h1l, h1u⟩ := hz
  have key : ∀ (s e : ℝ), s * s = 1 → |s| = 1 → -(h / 4) ≤ e → e ≤ h / 4 →
      (ℓ + 1) * h ≤ s * (s * ((ℓ + 1) * h + h / 4) + e) ∧
        s * (s * ((ℓ + 1) * h + h / 4) + e) ≤ (ℓ + 1) * h + h / 2 := by
    intro s e hs habs hel heu
    have hse : |s * e| ≤ h / 4 := by rw [abs_mul, habs, one_mul, abs_le]; exact ⟨hel, heu⟩
    have hexp : s * (s * ((ℓ + 1) * h + h / 4) + e) = ((ℓ + 1) * h + h / 4) + s * e := by
      rw [mul_add, ← mul_assoc, hs, one_mul]
    rw [hexp]
    constructor <;> linarith [(abs_le.1 hse).1, (abs_le.1 hse).2]
  have hi : ∀ i : Fin 2, -(h / 4) ≤ -(x₀ i + cornerSign c i * ((ℓ + 1) * h + h / 4)) + z i ∧
      -(x₀ i + cornerSign c i * ((ℓ + 1) * h + h / 4)) + z i ≤ h / 4 := by
    intro i; fin_cases i
    exacts [⟨h0l, h0u⟩, ⟨h1l, h1u⟩]
  have e : cornerSign c i * (z i - x₀ i) = cornerSign c i * (cornerSign c i * ((ℓ + 1) * h + h / 4) +
      (-(x₀ i + cornerSign c i * ((ℓ + 1) * h + h / 4)) + z i)) := by ring
  rw [e]
  exact key _ _ (cornerSign_sq c i) (abs_cornerSign c i) (hi i).1 (hi i).2

/-- A point `w` of a corner cell of level `≥ t` lies in the open quadrant `σ = cornerSign c` of any `z` with
`|z_i - x₀_i| < (t+1) h`: `σ_i (w_i - z_i) > 0`. -/
lemma cornerSign_mul_sub_pos {x₀ z w : Plane} {h : ℝ} {t ℓ : ℕ} {c : Fin 4} (hh : 0 < h) (htℓ : t ≤ ℓ)
    (hz : ∀ i, |z i - x₀ i| < (t + 1) * h) (hw : w ∈ boxGrowthCell x₀ h ℓ c) (i : Fin 2) :
    0 < cornerSign c i * (w i - z i) := by
  have h1 := (mem_boxGrowthCell hw i).1
  have h2 : cornerSign c i * (z i - x₀ i) < (t + 1) * h := by
    calc cornerSign c i * (z i - x₀ i) ≤ |cornerSign c i * (z i - x₀ i)| := le_abs_self _
      _ = |z i - x₀ i| := by rw [abs_mul, abs_cornerSign, one_mul]
      _ < (t + 1) * h := hz i
  have h3 : ((t : ℝ) + 1) * h ≤ ((ℓ : ℝ) + 1) * h := by
    have : (t : ℝ) ≤ ℓ := by exact_mod_cast htℓ
    nlinarith
  have : cornerSign c i * (w i - z i) = cornerSign c i * (w i - x₀ i) - cornerSign c i * (z i - x₀ i) := by ring
  rw [this]
  linarith

/-- A point of a corner cell of level `ℓ` is within `(ℓ+2) h` of `x₀` in each coordinate. -/
lemma abs_sub_lt_of_mem_boxGrowthCell {x₀ w : Plane} {h : ℝ} {ℓ : ℕ} {c : Fin 4} (hh : 0 < h)
    (hw : w ∈ boxGrowthCell x₀ h ℓ c) (i : Fin 2) : |w i - x₀ i| < ((ℓ + 1 : ℕ) + 1) * h := by
  obtain ⟨h1, h2⟩ := mem_boxGrowthCell hw i
  have e : |w i - x₀ i| = |cornerSign c i * (w i - x₀ i)| := by rw [abs_mul, abs_cornerSign, one_mul]
  rw [e, abs_lt]
  push_cast
  have : (0 : ℝ) ≤ (ℓ + 1) * h := by positivity
  constructor <;> nlinarith

/-- **Step 2 of the proof of Lemma 7.4**: the induction over the good levels, from the
outside in. If every `z` with `|z_i - x₀_i| < (m+1) h` has `u_A(z) ≥ K`, then
`u_A(x₀) ≥ K + #{good levels ℓ < m}`. At a good level `ℓ` the four cells contain points of `A` which lie in the
four open quadrants of every `z` with `|z_i - x₀_i| < (ℓ+1) h` (the observation), and
`Lemma74ConePeelStep` adds `1`. -/
theorem boxGrowth_chain (hpeel : Lemma74ConePeelStep) {φ : PlanarNorm} {A : Set Plane} (hA : A.Finite)
    {p : Plane} (hp : p ∈ φ.cornerSet) (hQ : φ.flatCone p = upperRightQuadrant) {x₀ : Plane} {h : ℝ}
    (hh : 0 < h) (m : ℕ) (K : ℕ∞)
    (hbase : ∀ z : Plane, (∀ i, |z i - x₀ i| < ((m : ℝ) + 1) * h) → K ≤ height φ A z) :
    K + (boxGrowthGoodLevels A x₀ h m).card ≤ height φ A x₀ := by
  classical
  set G := boxGrowthGoodLevels A x₀ h m with hG
  have key : ∀ d t : ℕ, t + d = m → ∀ z : Plane, (∀ i, |z i - x₀ i| < ((t : ℝ) + 1) * h) →
      K + (G.filter (t ≤ ·)).card ≤ height φ A z := by
    intro d
    induction d with
    | zero =>
      intro t ht z hz
      have htm : t = m := by omega
      subst htm
      have hempty : G.filter (t ≤ ·) = ∅ := by
        ext ℓ
        simp only [hG, boxGrowthGoodLevels, Finset.mem_filter, Finset.mem_range, Finset.notMem_empty,
          iff_false]
        rintro ⟨⟨h1, _⟩, h2⟩
        omega
      rw [hempty, Finset.card_empty, Nat.cast_zero, add_zero]
      exact hbase z hz
    | succ d ih =>
      intro t ht z hz
      have IH := ih (t + 1) (by omega)
      by_cases htG : t ∈ G
      · have hins : G.filter (t ≤ ·) = insert t (G.filter (t + 1 ≤ ·)) := by
          ext ℓ
          simp only [Finset.mem_filter, Finset.mem_insert]
          constructor
          · rintro ⟨hℓ, htℓ⟩
            rcases Nat.eq_or_lt_of_le htℓ with h' | h'
            · exact Or.inl h'.symm
            · exact Or.inr ⟨hℓ, h'⟩
          · rintro (rfl | ⟨hℓ, h'⟩)
            · exact ⟨htG, le_rfl⟩
            · exact ⟨hℓ, by omega⟩
        have hnot : t ∉ G.filter (t + 1 ≤ ·) := by simp
        rw [hins, Finset.card_insert_of_notMem hnot]
        have hgood : ∀ c : Fin 4, (A ∩ boxGrowthCell x₀ h t c).Nonempty := by
          have := (Finset.mem_filter.1 htG).2
          exact this
        choose w hw using hgood
        have hwK : ∀ c, K + (G.filter (t + 1 ≤ ·)).card ≤ height φ A (w c) := fun c =>
          IH (w c) fun i => abs_sub_lt_of_mem_boxGrowthCell hh (hw c).2 i
        have hc : ∀ c i, 0 < cornerSign c i * (w c i - z i) := fun c i =>
          cornerSign_mul_sub_pos hh le_rfl hz (hw c).2 i
        have h00 := hc 0 0
        have h01 := hc 0 1
        have h10 := hc 1 0
        have h11 := hc 1 1
        have h20 := hc 2 0
        have h21 := hc 2 1
        have h30 := hc 3 0
        have h31 := hc 3 1
        norm_num at h00 h01 h10 h11 h20 h21 h30 h31
        have hstep := hpeel φ A hA p hp z (w 0) (w 3) (w 2) (w 1)
          (PlanarNorm.mem_vadd_interior_flatCone_of_lt hQ (by linarith) (by linarith))
          (PlanarNorm.mem_vadd_neg_interior_flatCone_of_lt hQ (by linarith) (by linarith))
          (PlanarNorm.mem_vadd_interior_facetCone_of_lt hp hQ (by linarith) (by linarith))
          (PlanarNorm.mem_vadd_neg_interior_facetCone_of_lt hp hQ (by linarith) (by linarith))
          (hw 0).1 (hw 3).1 (hw 2).1 (hw 1).1
        calc K + ((((G.filter (t + 1 ≤ ·)).card + 1 : ℕ)) : ℕ∞)
            = (K + (G.filter (t + 1 ≤ ·)).card) + 1 := by push_cast; ring
          _ ≤ min (min (height φ A (w 0)) (height φ A (w 3)))
                (min (height φ A (w 2)) (height φ A (w 1))) + 1 :=
            add_le_add (le_min (le_min (hwK 0) (hwK 3)) (le_min (hwK 2) (hwK 1))) le_rfl
          _ ≤ height φ A z := hstep
      · have heq : G.filter (t ≤ ·) = G.filter (t + 1 ≤ ·) := by
          ext ℓ
          simp only [Finset.mem_filter]
          constructor
          · rintro ⟨hℓ, htℓ⟩
            refine ⟨hℓ, ?_⟩
            rcases Nat.eq_or_lt_of_le htℓ with h' | h'
            · exact absurd (h' ▸ hℓ) htG
            · exact h'
          · rintro ⟨hℓ, h'⟩
            exact ⟨hℓ, by omega⟩
        rw [heq]
        refine IH z fun i => (hz i).trans_le ?_
        push_cast
        nlinarith
  have := key m 0 (zero_add m) x₀ fun i => by simp only [sub_self, abs_zero, Nat.cast_zero, zero_add, one_mul]; exact hh
  simpa using this

/-! ### The scales and the counting step -/

/-- The scale `L(t) = √(24/t)`: cells of side `L(t) n^{-1/2}/2` have mean `≥ n (t/2) L(t)²/(4n) = 3` under the
intensity `nf` where `f > t/2`, so they are empty with probability `≤ e^{-3} < 1/8`. -/
noncomputable def boxGrowthScale (t : ℝ) : ℝ := Real.sqrt (24 / t)

/-- The level spacing `h_n = L(t) n^{-1/2}` (`n = 0` gives `h_0 = 0`, never used: the statements are for large
`n`). -/
noncomputable def boxGrowthSide (t : ℝ) (n : ℕ) : ℝ := boxGrowthScale t / Real.sqrt n

/-- The number of levels `m_n = ⌊a/h_n⌋ - 1` (the paper's `m = ⌈a √n⌉`), chosen so that
`(m_n + 1) h_n ≤ a`: all cells lie in `x₀ + [-a, a]²`. -/
noncomputable def boxGrowthDepth (a t : ℝ) (n : ℕ) : ℕ := ⌊a / boxGrowthSide t n⌋₊ - 1

/-- **Step 1 of the proof of Lemma 7.4** (with the repair of the strong law of large numbers by a
Chernoff bound and the Borel-Cantelli lemma, valid for every coupling of the `X_{nf}`): on an event of probability
one, for every `x₀ ∈ ℚ²` and `a ∈ ℚ ∩ (0, ∞)` with `x₀ + [-a, a]² ⊆ {f > f(x₀)/2}`, for all `n` large at least a
quarter of the `m_n` levels are good. -/
def Lemma74CellCountStep : Prop :=
  ∀ (U : Set Plane) (f : Plane → ℝ), IsOpen U → Bornology.IsBounded U → IsAdmissibleDensity U f →
  ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → Set Plane),
    (∀ n : ℕ, IsPoissonPointProcess P (X n) (poissonIntensity U fun x => (n : ℝ) * f x)) →
    ∀ᵐ ω ∂P, ∀ x₀ ∈ rationalPoints, ∀ a : ℚ, 0 < a →
      x₀ +ᵥ rect (pt (-a) (-a)) (pt a a) ⊆ {x | x ∈ U ∧ f x₀ / 2 < f x} →
      ∀ᶠ n : ℕ in atTop, (boxGrowthDepth a (f x₀) n : ℝ) ≤
        4 * ((boxGrowthGoodLevels (X n ω) x₀ (boxGrowthSide (f x₀) n) (boxGrowthDepth a (f x₀) n)).card : ℝ)

/-- **Lemma 7.4 from its steps**, with
`ρ(t) = 1/(8 L(t)) = 1/(8 √(24/t))`. Step 3 is the a.s. event of `Lemma74CellCountStep`, indexed by
`(x₀, a)`, intersected with the a.s. finiteness of every `X_{nf}`. -/
theorem lemma74_of_steps (hmono : Lemma74ConeMonotoneStep) (hpeel : Lemma74ConePeelStep)
    (hcount : Lemma74CellCountStep.{u}) : Lemma74BoxGrowthStmt.{u} := by
  intro φ p hp hQ
  refine ⟨fun t => 1 / (8 * boxGrowthScale t), fun t ht => ?_, ?_⟩
  · have : 0 < boxGrowthScale t := Real.sqrt_pos.2 (by positivity)
    positivity
  intro U f hU hUb hf Ω _ P _ X hX
  have hfin : ∀ᵐ ω ∂P, ∀ n, (X n ω).Finite := by
    refine ae_all_iff.2 fun n => ?_
    have := (hX n).ae_finite_inter MeasurableSet.univ (hf.poissonIntensity_lt_top hUb n _)
    simpa using this
  filter_upwards [hfin, hcount U f hU hUb hf Ω P X hX] with ω hfinω hcω
  intro x₀ hx₀ a ha hbox yPP yPM yMP yMM hPP hPM hMP hMM
  have hx₀box : x₀ ∈ x₀ +ᵥ rect (pt (-a) (-a)) (pt a a) := by
    refine ⟨0, ?_, by simp⟩
    have : (0 : ℝ) ≤ a := by exact_mod_cast ha.le
    simp only [rect, Set.mem_setOf_eq, PiLp.zero_apply, pt_zero, pt_one]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
  have hfx₀ : 0 < f x₀ := by have := (hbox hx₀box).2; linarith
  set L := boxGrowthScale (f x₀) with hLdef
  have hL : 0 < L := Real.sqrt_pos.2 (by positivity)
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have hlarge : ∀ᶠ n : ℕ in atTop, 4 ≤ (a : ℝ) / L * Real.sqrt n :=
    ((Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop
      (by positivity)).eventually_ge_atTop 4
  filter_upwards [hcω x₀ hx₀ a ha hbox, hlarge] with n hn hq
  set A := X n ω with hAdef
  have hA : A.Finite := hfinω n
  set h := boxGrowthSide (f x₀) n with hhdef
  set m := boxGrowthDepth a (f x₀) n with hmdef
  have hsqrt : 0 < Real.sqrt n := by
    rcases (Real.sqrt_nonneg (n : ℝ)).lt_or_eq with h' | h'
    · exact h'
    · rw [← h', mul_zero] at hq; norm_num at hq
  have hh : 0 < h := div_pos hL hsqrt
  have hah : (a : ℝ) / h = (a / L) * Real.sqrt n := by
    rw [hhdef, boxGrowthSide, ← hLdef]
    field_simp
  have hfl1 : 1 ≤ ⌊(a : ℝ) / h⌋₊ := Nat.le_floor (by rw [hah]; push_cast; linarith)
  have hmcast : (m : ℝ) + 1 = ⌊(a : ℝ) / h⌋₊ := by
    rw [hmdef, boxGrowthDepth, ← hhdef, Nat.cast_sub hfl1, Nat.cast_one, sub_add_cancel]
  have hm1 : ((m : ℝ) + 1) * h ≤ a := by
    rw [hmcast]
    calc (⌊(a : ℝ) / h⌋₊ : ℝ) * h ≤ (a / h) * h :=
          mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity)) hh.le
      _ = a := div_mul_cancel₀ _ hh.ne'
  have hm2 : (a / L) * Real.sqrt n - 2 ≤ m := by
    have := Nat.lt_floor_add_one ((a : ℝ) / h)
    rw [← hmcast, hah] at this
    linarith
  set K := min (min (height φ A yPP) (height φ A yMM)) (min (height φ A yMP) (height φ A yPM)) with hK
  have hbase : ∀ z : Plane, (∀ i, |z i - x₀ i| < ((m : ℝ) + 1) * h) → K ≤ height φ A z := by
    intro z hz
    have hz0 := abs_lt.1 ((hz 0).trans_le hm1)
    have hz1 := abs_lt.1 ((hz 1).trans_le hm1)
    obtain ⟨hPP0, hPP1⟩ := PlanarNorm.le_of_mem_vadd_interior_flatCone hQ hPP
    obtain ⟨hMM0, hMM1⟩ := PlanarNorm.le_of_mem_vadd_neg_interior_flatCone hQ hMM
    obtain ⟨hMP0, hMP1⟩ := PlanarNorm.le_of_mem_vadd_interior_facetCone hp hQ hMP
    obtain ⟨hPM0, hPM1⟩ := PlanarNorm.le_of_mem_vadd_neg_interior_facetCone hp hQ hPM
    simp only [PiLp.add_apply, pt_zero, pt_one] at hPP0 hPP1 hMM0 hMM1 hMP0 hMP1 hPM0 hPM1
    exact hmono φ A hA p hp z yPP yMM yMP yPM
      (PlanarNorm.mem_vadd_interior_flatCone_of_lt hQ (by linarith) (by linarith))
      (PlanarNorm.mem_vadd_neg_interior_flatCone_of_lt hQ (by linarith) (by linarith))
      (PlanarNorm.mem_vadd_interior_facetCone_of_lt hp hQ (by linarith) (by linarith))
      (PlanarNorm.mem_vadd_neg_interior_facetCone_of_lt hp hQ (by linarith) (by linarith))
  have hchain := boxGrowth_chain hpeel hA hp hQ hh m K hbase
  set G := (boxGrowthGoodLevels A x₀ h m).card with hGdef
  have hG : (a / L) * Real.sqrt n / 8 ≤ G := by linarith
  -- heights as natural numbers
  rw [hK, ← natCast_toNat_height hA yPP, ← natCast_toNat_height hA yMM, ← natCast_toNat_height hA yMP,
    ← natCast_toNat_height hA yPM, ← natCast_toNat_height hA x₀] at hchain
  have hcm : ∀ a b : ℕ, ((min a b : ℕ) : ℕ∞) = min (a : ℕ∞) b := fun a b => Nat.mono_cast.map_min
  rw [← hcm, ← hcm, ← hcm, ← Nat.cast_add] at hchain
  have hnat : min (min (height φ A yPP).toNat (height φ A yMM).toNat)
      (min (height φ A yMP).toNat (height φ A yPM).toNat) + G ≤ (height φ A x₀).toNat := by
    exact_mod_cast hchain
  have hreal : (min (min (heightReal φ A yPP) (heightReal φ A yMM))
      (min (heightReal φ A yMP) (heightReal φ A yPM))) + G ≤ heightReal φ A x₀ := by
    simp only [heightReal]
    exact_mod_cast hnat
  have hmin : min (min (heightReal φ A yPP) (heightReal φ A yPM))
      (min (heightReal φ A yMP) (heightReal φ A yMM)) ≤
      min (min (heightReal φ A yPP) (heightReal φ A yMM))
        (min (heightReal φ A yMP) (heightReal φ A yPM)) := by
    refine le_min (le_min ?_ ?_) (le_min ?_ ?_) <;> simp
  have hρ : 1 / (8 * L) * (a : ℝ) * Real.sqrt n = (a / L) * Real.sqrt n / 8 := by
    field_simp
  show _ + 1 / (8 * boxGrowthScale (f x₀)) * (a : ℝ) * Real.sqrt n ≤ _
  rw [← hLdef, hρ]
  linarith

end ParetoPeeling
