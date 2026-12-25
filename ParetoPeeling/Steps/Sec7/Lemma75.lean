import ParetoPeeling.Steps.Sec7.Lemma74

/-! # Steps of the proof of Lemma 7.5 (unidirectional growth)

Division into steps of the proof of Lemma 7.5 (`lemma:unidirectional-growth`,
proof sketched).

**Frames.** The printed proof maps `[-a, 0] × [-b, b]` onto `[-√(ab), 0] × [-√(ab), √(ab)]` by
`T(v) = (√(b/a) v₁, √(a/b) v₂)` and repeats Lemma 7.4. Here `T` is not applied to the Poisson process:
the cells are rectangles of sides `h₁ = a h/√(ab)`, `h₂ = b h/√(ab)` (`h₁ h₂ = h²`), the image of the square grid
of side `h` under `T⁻¹`. So that the proof of Lemma 7.1 can use the lemma without its affine normalization of
`Q_p`, everything is written for a *frame* `(e₁, e₂)`, a basis of `ℝ²` whose four open quadrants
`frameQuadrant e₁ e₂ (±1) (±1) = {α e₁ + β e₂ | ±α > 0, ±β > 0}` play the roles of the four cones
`± int(Q_p)`, `± int(𝒬_p)` of Lemma 6.2 (ii) (`IsPeelingFrame`); the box is the parallelogram
`x₀ + frameRect e₁ e₂ (-a) 0 (-b) b`. If `Q_p = [0, ∞)²` the standard basis is a peeling frame
(`isPeelingFrame_std`) and the parallelogram is `x₀ + [-a, 0] × [-b, b]` (`frameRect_std`).

**Deterministic step** (Step 2, "by dynamic programming"): `Lemma75ConeLayerStep` is the
height-value form of Lemma 6.2 (ii) in which each of the four points is either a point of `A` of height `≥ k` or an
arbitrary point of height `≥ k + 1` (`PeelReady`); then `u_A(x) ≥ k + 1`. In the chain, two of the four points are
points of the process in the two cells of a good level and the other two are `y^{+,+}`, `y^{+,-}`. (It contains
both `Lemma74ConePeelStep` and `Lemma74ConeMonotoneStep`.)

**Cells** (Step 1, modified as in Lemma 7.4): the two cells `planarGrowthCell` of level `ℓ`
(`c = 0` upper, `c = 1` lower) are `{x₀ + α e₁ + β e₂ | -α ∈ [(ℓ+1) h₁, (ℓ+1) h₁ + h₁/2], ±β ∈ [(ℓ+1) h₂, (ℓ+1) h₂ + h₂/2]}`.
A level is good if both cells meet `A` (the paper's `A_ℓ = 1`). `planarGrowth_chain` is Step 2.

**Counting** (`Lemma75CellCountStep`, Step 1 repaired as in `Lemma74CellCountStep`): with `h_n = κ/√(f(x₀) n)` and
`κ > 0` depending only on the frame, every cell has mean `≥ 3`; Hoeffding's inequality and the Borel-Cantelli lemma
give, a.s., for every rational `(x₀, a, b)`, eventually `#good ≥ m_n/4` with `m_n = ⌊√(ab)/h_n⌋ - 1`.

`frameGrowth_of_steps` is Lemma 7.5 in a frame (`FrameGrowth`), `lemma75_of_steps` the printed statement. Lemma 7.4
itself is not used: its conclusion (growth around the centre of a square from four corner points) does not give the
one-sided growth from a half-box; its steps and its counting argument are reused instead. Proposition 7.2 is not
needed (see `ParetoPeeling.Steps.Sec7.Lemma74`).
-/

open MeasureTheory ProbabilityTheory Filter
open scoped InnerProductSpace Pointwise ENNReal

universe u

namespace ParetoPeeling

/-! ### Strict quadrant facts for `Q_p = [0, ∞)²` -/

namespace PlanarNorm

variable {φ : PlanarNorm} {p : Plane}

/-- With `Q_p = [0, ∞)²`: `y ∈ x + int(Q_p)` gives `x < y` in both coordinates. -/
theorem lt_of_mem_vadd_interior_flatCone (hQ : φ.flatCone p = upperRightQuadrant) {x y : Plane}
    (h : y ∈ x +ᵥ interior (φ.flatCone p)) : x 0 < y 0 ∧ x 1 < y 1 := by
  rw [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, hQ] at h
  obtain ⟨t, ht, h1⟩ := exists_pos_add_smul_mem_of_mem_interior h (pt (-1) 0)
  obtain ⟨s, hs, h2⟩ := exists_pos_add_smul_mem_of_mem_interior h (pt 0 (-1))
  simp only [upperRightQuadrant, Set.mem_setOf_eq, PiLp.add_apply, PiLp.neg_apply, PiLp.smul_apply,
    smul_eq_mul, pt_zero, pt_one] at h1 h2
  constructor <;> linarith [h1.1, h2.2]

/-- With `Q_p = [0, ∞)²`: `y ∈ x - int(𝒬_p)` gives `x₁ < y₁` and `y₂ < x₂`. -/
theorem lt_of_mem_vadd_neg_interior_facetCone (hp : p ∈ φ.cornerSet) (hQ : φ.flatCone p = upperRightQuadrant)
    {x y : Plane} (h : y ∈ x +ᵥ -interior (φ.facetCone p)) : x 0 < y 0 ∧ y 1 < x 1 := by
  rw [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, Set.mem_neg,
    facetCone_eq_of_flatCone_eq_upperRightQuadrant hp hQ] at h
  obtain ⟨t, ht, h1⟩ := exists_pos_add_smul_mem_of_mem_interior h (pt 1 0)
  obtain ⟨s, hs, h2⟩ := exists_pos_add_smul_mem_of_mem_interior h (pt 0 (-1))
  simp only [Set.mem_setOf_eq, PiLp.add_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul, pt_zero,
    pt_one, neg_add_rev, neg_neg] at h1 h2
  constructor <;> linarith [h1.1, h2.2]

end PlanarNorm

/-! ### Frames -/

/-- The parallelogram `{α e₁ + β e₂ | a₁ ≤ α ≤ a₂, b₁ ≤ β ≤ b₂}` of the frame `(e₁, e₂)`. For the standard basis it
is the rectangle `[a₁, a₂] × [b₁, b₂]` (`frameRect_std`), e.g. the box `[-a, 0] × [-b, b]` of Lemma 7.5. -/
def frameRect (e₁ e₂ : Plane) (a₁ a₂ b₁ b₂ : ℝ) : Set Plane :=
  {x | ∃ α β : ℝ, a₁ ≤ α ∧ α ≤ a₂ ∧ b₁ ≤ β ∧ β ≤ b₂ ∧ x = α • e₁ + β • e₂}

/-- The open quadrant `{α e₁ + β e₂ | s α > 0, t β > 0}` of the frame `(e₁, e₂)` (signs `s, t = ±1`). For the
standard basis and `Q_p = [0, ∞)²` the four quadrants are the four cones `± int(Q_p)`, `± int(𝒬_p)` of Lemma 6.2 (ii)
and of Lemma 7.5. -/
def frameQuadrant (e₁ e₂ : Plane) (s t : ℝ) : Set Plane :=
  {x | ∃ α β : ℝ, 0 < s * α ∧ 0 < t * β ∧ x = α • e₁ + β • e₂}

lemma mem_vadd_frameQuadrant {e₁ e₂ x y : Plane} {s t : ℝ} :
    y ∈ x +ᵥ frameQuadrant e₁ e₂ s t ↔ ∃ α β : ℝ, 0 < s * α ∧ 0 < t * β ∧ y = x + (α • e₁ + β • e₂) := by
  rw [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add]
  constructor
  · rintro ⟨α, β, h1, h2, h⟩
    exact ⟨α, β, h1, h2, by rw [← h]; abel⟩
  · rintro ⟨α, β, h1, h2, rfl⟩
    exact ⟨α, β, h1, h2, by abel⟩

lemma mem_vadd_frameRect {e₁ e₂ x y : Plane} {a₁ a₂ b₁ b₂ : ℝ} :
    y ∈ x +ᵥ frameRect e₁ e₂ a₁ a₂ b₁ b₂ ↔
      ∃ α β : ℝ, a₁ ≤ α ∧ α ≤ a₂ ∧ b₁ ≤ β ∧ β ≤ b₂ ∧ y = x + (α • e₁ + β • e₂) := by
  rw [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add]
  constructor
  · rintro ⟨α, β, h1, h2, h3, h4, h⟩
    exact ⟨α, β, h1, h2, h3, h4, by rw [← h]; abel⟩
  · rintro ⟨α, β, h1, h2, h3, h4, rfl⟩
    exact ⟨α, β, h1, h2, h3, h4, by abel⟩

/-- The quadrants of the standard frame. -/
lemma mem_vadd_frameQuadrant_std {x y : Plane} {s t : ℝ} :
    y ∈ x +ᵥ frameQuadrant (pt 1 0) (pt 0 1) s t ↔ 0 < s * (y 0 - x 0) ∧ 0 < t * (y 1 - x 1) := by
  rw [mem_vadd_frameQuadrant]
  constructor
  · rintro ⟨α, β, h1, h2, rfl⟩
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, pt_zero, pt_one]
    constructor
    · convert h1 using 2; ring
    · convert h2 using 2; ring
  · rintro ⟨h1, h2⟩
    refine ⟨y 0 - x 0, y 1 - x 1, h1, h2, plane_ext_iff.2 ⟨?_, ?_⟩⟩ <;>
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, pt_zero, pt_one] <;> ring

/-- The parallelograms of the standard frame are the rectangles. -/
lemma frameRect_std (a₁ a₂ b₁ b₂ : ℝ) :
    frameRect (pt 1 0) (pt 0 1) a₁ a₂ b₁ b₂ = rect (pt a₁ b₁) (pt a₂ b₂) := by
  ext z
  simp only [frameRect, rect, Set.mem_setOf_eq, pt_zero, pt_one]
  constructor
  · rintro ⟨α, β, h1, h2, h3, h4, rfl⟩
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, pt_zero, pt_one, mul_one, mul_zero, add_zero,
      zero_add]
    exact ⟨h1, h2, h3, h4⟩
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨z 0, z 1, h1, h2, h3, h4, plane_ext_iff.2 ⟨?_, ?_⟩⟩ <;>
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, pt_zero, pt_one] <;> ring

/-! ### The deterministic step -/

/-- `y` is *ready at level `k`* for `A`: either `y ∈ A` and `u_A(y) ≥ k`, or `u_A(y) ≥ k + 1`. Both kinds of
points force `u_A ≥ k + 1` through the four cones (`Lemma75ConeLayerStep`): the first lie in `A ∩ int(E_k(A))`,
the second in `int(E_{k+1}(A)) = int(𝒫(A ∩ int(E_k(A))))`. -/
def PeelReady (φ : PlanarNorm) (A : Set Plane) (k : ℕ) (y : Plane) : Prop :=
  (y ∈ A ∧ (k : ℕ∞) ≤ height φ A y) ∨ ((k + 1 : ℕ) : ℕ∞) ≤ height φ A y

/-- **Step of Lemma 7.5** ("by dynamic programming"; the height-value form of Lemma 6.2 (ii)):
for a finite `A`, `p ∈ 𝒩*` and points `y₁^± ∈ x ± int(Q_p)`, `y₂^± ∈ x ± int(𝒬_p)` that are all ready at
level `k`, `u_A(x) ≥ k + 1`. -/
def Lemma75ConeLayerStep : Prop :=
  ∀ (φ : PlanarNorm) (A : Set Plane), A.Finite → ∀ p ∈ φ.cornerSet, ∀ (k : ℕ) (x y₁p y₁m y₂p y₂m : Plane),
    y₁p ∈ x +ᵥ interior (φ.flatCone p) → y₁m ∈ x +ᵥ -interior (φ.flatCone p) →
    y₂p ∈ x +ᵥ interior (φ.facetCone p) → y₂m ∈ x +ᵥ -interior (φ.facetCone p) →
    PeelReady φ A k y₁p → PeelReady φ A k y₁m → PeelReady φ A k y₂p → PeelReady φ A k y₂m →
    ((k + 1 : ℕ) : ℕ∞) ≤ height φ A x

/-- `(e₁, e₂)` is a *peeling frame* for `φ`: four points, one in each open quadrant of the frame at `x`, all ready
at level `k` for a finite `A`, force `u_A(x) ≥ k + 1`. This holds when the four quadrants are the four cones
`± int(Q_p)`, `± int(𝒬_p)` of some `p ∈ 𝒩*` (`isPeelingFrame_std`, and `ParetoPeeling.Steps.Sec7.Lemma71`). -/
def IsPeelingFrame (φ : PlanarNorm) (e₁ e₂ : Plane) : Prop :=
  ∀ (A : Set Plane), A.Finite → ∀ (k : ℕ) (x y₁ y₂ y₃ y₄ : Plane),
    y₁ ∈ x +ᵥ frameQuadrant e₁ e₂ 1 1 → y₂ ∈ x +ᵥ frameQuadrant e₁ e₂ 1 (-1) →
    y₃ ∈ x +ᵥ frameQuadrant e₁ e₂ (-1) 1 → y₄ ∈ x +ᵥ frameQuadrant e₁ e₂ (-1) (-1) →
    PeelReady φ A k y₁ → PeelReady φ A k y₂ → PeelReady φ A k y₃ → PeelReady φ A k y₄ →
    ((k + 1 : ℕ) : ℕ∞) ≤ height φ A x

/-- If `Q_p = [0, ∞)²` for `p ∈ 𝒩*`, the standard basis is a peeling frame (its quadrants are the four cones,
`𝒬_p = (-∞, 0] × [0, ∞)`). -/
theorem isPeelingFrame_std (hlayer : Lemma75ConeLayerStep) {φ : PlanarNorm} {p : Plane} (hp : p ∈ φ.cornerSet)
    (hQ : φ.flatCone p = upperRightQuadrant) : IsPeelingFrame φ (pt 1 0) (pt 0 1) := by
  intro A hA k x y₁ y₂ y₃ y₄ h₁ h₂ h₃ h₄ r₁ r₂ r₃ r₄
  rw [mem_vadd_frameQuadrant_std] at h₁ h₂ h₃ h₄
  obtain ⟨h₁0, h₁1⟩ := h₁
  obtain ⟨h₂0, h₂1⟩ := h₂
  obtain ⟨h₃0, h₃1⟩ := h₃
  obtain ⟨h₄0, h₄1⟩ := h₄
  exact hlayer φ A hA p hp k x y₁ y₄ y₃ y₂
    (PlanarNorm.mem_vadd_interior_flatCone_of_lt hQ (by linarith) (by linarith))
    (PlanarNorm.mem_vadd_neg_interior_flatCone_of_lt hQ (by linarith) (by linarith))
    (PlanarNorm.mem_vadd_interior_facetCone_of_lt hp hQ (by linarith) (by linarith))
    (PlanarNorm.mem_vadd_neg_interior_facetCone_of_lt hp hQ (by linarith) (by linarith))
    r₁ r₄ r₃ r₂

/-! ### The cells and the chain -/

/-- The sign of the two cells of a level: `c = 0` upper (`+1`), `c = 1` lower (`-1`) (the superscripts of the cubes
`R_{(-ℓ, ±ℓ)}`). -/
def halfSign (c : Fin 2) : ℝ := ![1, -1] c

@[simp] lemma halfSign_zero : halfSign 0 = 1 := rfl
@[simp] lemma halfSign_one : halfSign 1 = -1 := rfl

lemma abs_halfSign (c : Fin 2) : |halfSign c| = 1 := by
  fin_cases c <;> norm_num [halfSign]

/-- The cell of level `ℓ` and sign `c` (the cubes `R_{(-ℓ, ±ℓ)}` of Step 1, here rectangles of sides
`h₁/2`, `h₂/2` in the frame `(e₁, e₂)`): `{x₀ + α e₁ + β e₂ | -α ∈ [(ℓ+1) h₁, (ℓ+1) h₁ + h₁/2],
σ β ∈ [(ℓ+1) h₂, (ℓ+1) h₂ + h₂/2]}`, `σ = halfSign c`. -/
def planarGrowthCell (e₁ e₂ x₀ : Plane) (h₁ h₂ : ℝ) (ℓ : ℕ) (c : Fin 2) : Set Plane :=
  {x | ∃ α β : ℝ, (ℓ + 1) * h₁ ≤ -α ∧ -α ≤ (ℓ + 1) * h₁ + h₁ / 2 ∧
    (ℓ + 1) * h₂ ≤ halfSign c * β ∧ halfSign c * β ≤ (ℓ + 1) * h₂ + h₂ / 2 ∧ x = x₀ + (α • e₁ + β • e₂)}

/-- The region of level `t` of the chain of Step 2: `{x₀ + α e₁ + β e₂ | -(t+1) h₁ < α ≤ 0, |β| < (t+1) h₂}`. -/
def planarGrowthRegion (e₁ e₂ x₀ : Plane) (h₁ h₂ : ℝ) (t : ℕ) : Set Plane :=
  {x | ∃ α β : ℝ, -((t + 1) * h₁) < α ∧ α ≤ 0 ∧ |β| < (t + 1) * h₂ ∧ x = x₀ + (α • e₁ + β • e₂)}

open Classical in
/-- The good levels `ℓ < m` (the indices with `A_ℓ = 1`): both cells of level `ℓ` meet `A`. -/
noncomputable def planarGrowthGoodLevels (e₁ e₂ : Plane) (A : Set Plane) (x₀ : Plane) (h₁ h₂ : ℝ) (m : ℕ) :
    Finset ℕ :=
  (Finset.range m).filter fun ℓ => ∀ c : Fin 2, (A ∩ planarGrowthCell e₁ e₂ x₀ h₁ h₂ ℓ c).Nonempty

lemma planarGrowthRegion_mono {e₁ e₂ x₀ : Plane} {h₁ h₂ : ℝ} (hh₁ : 0 < h₁) (hh₂ : 0 < h₂) {t t' : ℕ}
    (htt' : t ≤ t') : planarGrowthRegion e₁ e₂ x₀ h₁ h₂ t ⊆ planarGrowthRegion e₁ e₂ x₀ h₁ h₂ t' := by
  rintro z ⟨α, β, h1, h2, h3, rfl⟩
  have ht : (t : ℝ) ≤ t' := by exact_mod_cast htt'
  refine ⟨α, β, ?_, h2, ?_, rfl⟩ <;> nlinarith

/-- A cell of level `ℓ` lies in the region of level `ℓ + 1`. -/
lemma planarGrowthCell_subset_region {e₁ e₂ x₀ w : Plane} {h₁ h₂ : ℝ} (hh₁ : 0 < h₁) (hh₂ : 0 < h₂) {ℓ : ℕ}
    {c : Fin 2} (hw : w ∈ planarGrowthCell e₁ e₂ x₀ h₁ h₂ ℓ c) :
    w ∈ planarGrowthRegion e₁ e₂ x₀ h₁ h₂ (ℓ + 1) := by
  obtain ⟨α, β, h1, h2, h3, h4, rfl⟩ := hw
  have hl1 : (0 : ℝ) < (ℓ + 1) * h₁ := by positivity
  have hl2 : (0 : ℝ) ≤ (ℓ + 1) * h₂ := by positivity
  refine ⟨α, β, ?_, by linarith, ?_, rfl⟩
  · push_cast
    nlinarith
  · have e : |β| = |halfSign c * β| := by rw [abs_mul, abs_halfSign, one_mul]
    rw [e, abs_lt]
    push_cast
    constructor <;> nlinarith

/-- A point of a cell of level `ℓ ≥ t` lies in the quadrant `(-1, σ)` of every point of the region of level `t`. -/
lemma planarGrowthCell_mem_quadrant {e₁ e₂ x₀ z w : Plane} {h₁ h₂ : ℝ} (hh₁ : 0 < h₁) (hh₂ : 0 < h₂) {t ℓ : ℕ}
    {c : Fin 2} (htℓ : t ≤ ℓ) (hz : z ∈ planarGrowthRegion e₁ e₂ x₀ h₁ h₂ t)
    (hw : w ∈ planarGrowthCell e₁ e₂ x₀ h₁ h₂ ℓ c) : w ∈ z +ᵥ frameQuadrant e₁ e₂ (-1) (halfSign c) := by
  obtain ⟨α, β, hα1, -, hβ, rfl⟩ := hz
  obtain ⟨α', β', h1, -, h3, -, rfl⟩ := hw
  have ht : (t : ℝ) ≤ ℓ := by exact_mod_cast htℓ
  have e1 : ((t : ℝ) + 1) * h₁ ≤ ((ℓ : ℝ) + 1) * h₁ := by nlinarith
  have e2 : ((t : ℝ) + 1) * h₂ ≤ ((ℓ : ℝ) + 1) * h₂ := by nlinarith
  refine mem_vadd_frameQuadrant.2 ⟨α' - α, β' - β, by linarith, ?_, ?_⟩
  · have hsb : halfSign c * β ≤ |β| := by
      calc halfSign c * β ≤ |halfSign c * β| := le_abs_self _
        _ = |β| := by rw [abs_mul, abs_halfSign, one_mul]
    have : halfSign c * (β' - β) = halfSign c * β' - halfSign c * β := by ring
    rw [this]
    linarith
  · simp only [sub_smul]
    abel

/-- `y^{+,+}` lies in the quadrant `(1, 1)` of every point of the region of level `t`, `(t+1) h₂ ≤ b`. -/
lemma planarGrowth_mem_quadrant_plus {e₁ e₂ x₀ z y : Plane} {h₁ h₂ b : ℝ} {t : ℕ}
    (htb : ((t : ℝ) + 1) * h₂ ≤ b) (hz : z ∈ planarGrowthRegion e₁ e₂ x₀ h₁ h₂ t)
    (hy : y ∈ (x₀ + b • e₂) +ᵥ frameQuadrant e₁ e₂ 1 1) : y ∈ z +ᵥ frameQuadrant e₁ e₂ 1 1 := by
  obtain ⟨α, β, -, hα0, hβ, rfl⟩ := hz
  obtain ⟨α', β', h1, h2, rfl⟩ := mem_vadd_frameQuadrant.1 hy
  have := (abs_lt.1 hβ).2
  refine mem_vadd_frameQuadrant.2 ⟨α' - α, b + β' - β, by linarith, by linarith, ?_⟩
  simp only [sub_smul, add_smul]
  abel

/-- `y^{+,-}` lies in the quadrant `(1, -1)` of every point of the region of level `t`, `(t+1) h₂ ≤ b`. -/
lemma planarGrowth_mem_quadrant_minus {e₁ e₂ x₀ z y : Plane} {h₁ h₂ b : ℝ} {t : ℕ}
    (htb : ((t : ℝ) + 1) * h₂ ≤ b) (hz : z ∈ planarGrowthRegion e₁ e₂ x₀ h₁ h₂ t)
    (hy : y ∈ (x₀ - b • e₂) +ᵥ frameQuadrant e₁ e₂ 1 (-1)) : y ∈ z +ᵥ frameQuadrant e₁ e₂ 1 (-1) := by
  obtain ⟨α, β, -, hα0, hβ, rfl⟩ := hz
  obtain ⟨α', β', h1, h2, rfl⟩ := mem_vadd_frameQuadrant.1 hy
  have := (abs_lt.1 hβ).1
  refine mem_vadd_frameQuadrant.2 ⟨α' - α, -b + β' - β, by linarith, by linarith, ?_⟩
  simp only [sub_smul, add_smul, neg_smul]
  abel

/-- **Step 2 of the proof of Lemma 7.5**: the induction over the good levels, from the outside in.
If `u_A ≥ K` on the region of level `m` (which lies in the box when `(m+1) h₁ ≤ a`, `(m+1) h₂ ≤ b`), then
`u_A(x₀) ≥ min(u_A(y^{+,+}), u_A(y^{+,-}), K + #{good levels ℓ < m})`. At a good level `t`, the two cells contain
points of `A` in the quadrants `(-1, ±1)` of every point `z` of the region of level `t`, while `y^{+,+}`, `y^{+,-}`
lie in its quadrants `(1, ±1)`; the peeling frame adds `1` up to the cap `min(u_A(y^{+,+}), u_A(y^{+,-}))`. -/
theorem planarGrowth_chain {φ : PlanarNorm} {e₁ e₂ : Plane} (hframe : IsPeelingFrame φ e₁ e₂) {A : Set Plane}
    (hA : A.Finite) {x₀ : Plane} {h₁ h₂ b : ℝ} (hh₁ : 0 < h₁) (hh₂ : 0 < h₂) (m : ℕ)
    (hmb : ((m : ℝ) + 1) * h₂ ≤ b) (K : ℕ) {yP yM : Plane}
    (hyP : yP ∈ (x₀ + b • e₂) +ᵥ frameQuadrant e₁ e₂ 1 1)
    (hyM : yM ∈ (x₀ - b • e₂) +ᵥ frameQuadrant e₁ e₂ 1 (-1))
    (hbase : ∀ z ∈ planarGrowthRegion e₁ e₂ x₀ h₁ h₂ m, (K : ℕ∞) ≤ height φ A z) :
    min (min (height φ A yP) (height φ A yM))
        (((K + (planarGrowthGoodLevels e₁ e₂ A x₀ h₁ h₂ m).card : ℕ)) : ℕ∞) ≤ height φ A x₀ := by
  classical
  set G := planarGrowthGoodLevels e₁ e₂ A x₀ h₁ h₂ m with hG
  set Y := min (height φ A yP) (height φ A yM) with hY
  obtain ⟨Yn, hYn⟩ : ∃ Yn : ℕ, (Yn : ℕ∞) = Y :=
    ENat.ne_top_iff_exists.1 (ne_top_of_le_ne_top (height_ne_top hA yP) (min_le_left _ _))
  have hcm : ∀ a b : ℕ, ((min a b : ℕ) : ℕ∞) = min (a : ℕ∞) b := fun a b => Nat.mono_cast.map_min
  have key : ∀ d t : ℕ, t + d = m → ∀ z ∈ planarGrowthRegion e₁ e₂ x₀ h₁ h₂ t,
      min Y (((K + (G.filter (t ≤ ·)).card : ℕ)) : ℕ∞) ≤ height φ A z := by
    intro d
    induction d with
    | zero =>
      intro t ht z hz
      have htm : t = m := by omega
      subst htm
      have hempty : G.filter (t ≤ ·) = ∅ := by
        ext ℓ
        simp only [hG, planarGrowthGoodLevels, Finset.mem_filter, Finset.mem_range, Finset.notMem_empty,
          iff_false]
        rintro ⟨⟨h1, _⟩, h2⟩
        omega
      rw [hempty, Finset.card_empty, add_zero]
      exact (min_le_right _ _).trans (hbase z hz)
    | succ d ih =>
      intro t ht z hz
      have IH := ih (t + 1) (by omega)
      have htm : t + 1 ≤ m := by omega
      have htb : ((t : ℝ) + 1) * h₂ ≤ b := by
        have : (t : ℝ) + 1 ≤ m := by exact_mod_cast htm
        nlinarith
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
        set c' := (G.filter (t + 1 ≤ ·)).card with hc'
        have hgood : ∀ c : Fin 2, (A ∩ planarGrowthCell e₁ e₂ x₀ h₁ h₂ t c).Nonempty :=
          (Finset.mem_filter.1 htG).2
        choose w hw using hgood
        have hwK : ∀ c, min Y (((K + c' : ℕ)) : ℕ∞) ≤ height φ A (w c) := fun c =>
          IH (w c) (planarGrowthCell_subset_region hh₁ hh₂ (hw c).2)
        rw [← hYn, ← hcm]
        set jn := min Yn (K + (c' + 1)) with hjn
        rcases Nat.eq_zero_or_pos jn with h0 | hpos
        · rw [h0, Nat.cast_zero]
          exact zero_le
        obtain ⟨k, hk⟩ : ∃ k, jn = k + 1 := ⟨jn - 1, by omega⟩
        rw [hk]
        have hkY : k + 1 ≤ Yn := by omega
        have hkK : k ≤ K + c' := by omega
        have hready_w : ∀ c, PeelReady φ A k (w c) := fun c => Or.inl ⟨(hw c).1, by
          calc (k : ℕ∞) ≤ ((min Yn (K + c') : ℕ) : ℕ∞) := Nat.cast_le.2 (le_min (by omega) hkK)
            _ = min Y (((K + c' : ℕ)) : ℕ∞) := by rw [hcm, hYn]
            _ ≤ height φ A (w c) := hwK c⟩
        have hreadyP : PeelReady φ A k yP := Or.inr (by
          calc ((k + 1 : ℕ) : ℕ∞) ≤ (Yn : ℕ∞) := Nat.cast_le.2 hkY
            _ = Y := hYn
            _ ≤ height φ A yP := min_le_left _ _)
        have hreadyM : PeelReady φ A k yM := Or.inr (by
          calc ((k + 1 : ℕ) : ℕ∞) ≤ (Yn : ℕ∞) := Nat.cast_le.2 hkY
            _ = Y := hYn
            _ ≤ height φ A yM := min_le_right _ _)
        have hq0 : w 0 ∈ z +ᵥ frameQuadrant e₁ e₂ (-1) 1 := by
          have := planarGrowthCell_mem_quadrant hh₁ hh₂ le_rfl hz (hw 0).2
          rwa [halfSign_zero] at this
        have hq1 : w 1 ∈ z +ᵥ frameQuadrant e₁ e₂ (-1) (-1) := by
          have := planarGrowthCell_mem_quadrant hh₁ hh₂ le_rfl hz (hw 1).2
          rwa [halfSign_one] at this
        exact hframe A hA k z yP yM (w 0) (w 1) (planarGrowth_mem_quadrant_plus htb hz hyP)
          (planarGrowth_mem_quadrant_minus htb hz hyM) hq0 hq1 hreadyP hreadyM (hready_w 0) (hready_w 1)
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
        exact IH z (planarGrowthRegion_mono hh₁ hh₂ (Nat.le_succ t) hz)
  have hx₀ : x₀ ∈ planarGrowthRegion e₁ e₂ x₀ h₁ h₂ 0 :=
    ⟨0, 0, by simp only [Nat.cast_zero, zero_add, one_mul]; linarith, le_rfl,
      by simp only [abs_zero, Nat.cast_zero, zero_add, one_mul]; exact hh₂, by simp⟩
  have := key m 0 (zero_add m) x₀ hx₀
  have hfilter : G.filter (0 ≤ ·) = G := Finset.filter_true_of_mem fun _ _ => Nat.zero_le _
  rw [hfilter] at this
  exact this

/-! ### The scales and the counting step -/

/-- The level spacing `h_n = κ/√(t n)` (`t = f(x₀)`; `n = 0` gives the junk value `h_0 = κ/0 = 0`, never used: the
statements are for large `n`). -/
noncomputable def planarGrowthSide (κ t : ℝ) (n : ℕ) : ℝ := κ / Real.sqrt (t * n)

/-- The side `h₁ = a h_n/√(ab)` of the cells along `e₁` (the image under `T⁻¹` of the grid of side
`h_n`). -/
noncomputable def planarGrowthSide₁ (κ a b t : ℝ) (n : ℕ) : ℝ := a * planarGrowthSide κ t n / Real.sqrt (a * b)

/-- The side `h₂ = b h_n/√(ab)` of the cells along `e₂`; `h₁ h₂ = h_n²`. -/
noncomputable def planarGrowthSide₂ (κ a b t : ℝ) (n : ℕ) : ℝ := b * planarGrowthSide κ t n / Real.sqrt (a * b)

/-- The number of levels `m_n = ⌊√(ab)/h_n⌋ - 1` (the paper's `m = ⌈d √n⌉`, `d = √(ab)`), chosen so that
`(m_n + 1) h₁ ≤ a` and `(m_n + 1) h₂ ≤ b`: all cells lie in the box. -/
noncomputable def planarGrowthDepth (κ a b t : ℝ) (n : ℕ) : ℕ :=
  ⌊Real.sqrt (a * b) / planarGrowthSide κ t n⌋₊ - 1

/-- **Step 1 of the proof of Lemma 7.5** (with the repair of Lemma 7.4: Hoeffding's inequality and
the Borel-Cantelli lemma instead of the strong law of large numbers): for every frame `(e₁, e₂)` there is `κ > 0` such
that, on an event of probability one, for every `x₀ ∈ ℚ²` and `a, b ∈ ℚ ∩ (0, ∞)` with
`x₀ + frameRect e₁ e₂ (-a) 0 (-b) b ⊆ {f > f(x₀)/2}`, for all `n` large at least a quarter of the `m_n` levels are
good. -/
def Lemma75CellCountStep : Prop :=
  ∀ e₁ e₂ : Plane, cross e₁ e₂ ≠ 0 → ∃ κ : ℝ, 0 < κ ∧
  ∀ (U : Set Plane) (f : Plane → ℝ), IsOpen U → Bornology.IsBounded U → IsAdmissibleDensity U f →
  ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → Set Plane),
    (∀ n : ℕ, IsPoissonPointProcess P (X n) (poissonIntensity U fun x => (n : ℝ) * f x)) →
    ∀ᵐ ω ∂P, ∀ x₀ ∈ rationalPoints, ∀ a b : ℚ, 0 < a → 0 < b →
      x₀ +ᵥ frameRect e₁ e₂ (-a) 0 (-b) b ⊆ {x | x ∈ U ∧ f x₀ / 2 < f x} →
      ∀ᶠ n : ℕ in atTop, (planarGrowthDepth κ a b (f x₀) n : ℝ) ≤
        4 * ((planarGrowthGoodLevels e₁ e₂ (X n ω) x₀ (planarGrowthSide₁ κ a b (f x₀) n)
          (planarGrowthSide₂ κ a b (f x₀) n) (planarGrowthDepth κ a b (f x₀) n)).card : ℝ)

/-- The conclusion of Lemma 7.5 in the frame `(e₁, e₂)`, with growth constant `c`, for one realization
`Y = (Y_n)_n` of the point sets (`Y_n = X_{nf}(ω)`): for `x₀ ∈ ℚ²`, `a, b ∈ ℚ ∩ (0, ∞)` with
`x₀ + frameRect e₁ e₂ (-a) 0 (-b) b ⊆ {f > f(x₀)/2}`, `yP ∈ x₀ + b e₂ + frameQuadrant (1, 1)`,
`yM ∈ x₀ - b e₂ + frameQuadrant (1, -1)` and `s` the minimum of `u_n = u_{Y_n}` over the parallelogram, for all `n`
large `u_n(x₀) ≥ min(u_n(yP), u_n(yM), s + c √(f(x₀) a b n))`. -/
def FrameGrowthAt (φ : PlanarNorm) (U : Set Plane) (f : Plane → ℝ) (Y : ℕ → Set Plane) (e₁ e₂ : Plane)
    (c : ℝ) : Prop :=
  ∀ x₀ ∈ rationalPoints, ∀ a b : ℚ, 0 < a → 0 < b →
    x₀ +ᵥ frameRect e₁ e₂ (-a) 0 (-b) b ⊆ {x | x ∈ U ∧ f x₀ / 2 < f x} →
    ∀ yP yM : Plane, yP ∈ (x₀ + (b : ℝ) • e₂) +ᵥ frameQuadrant e₁ e₂ 1 1 →
      yM ∈ (x₀ - (b : ℝ) • e₂) +ᵥ frameQuadrant e₁ e₂ 1 (-1) →
      ∀ᶠ n : ℕ in atTop,
        min (min (heightReal φ (Y n) yP) (heightReal φ (Y n) yM))
            (sInf (heightReal φ (Y n) '' (x₀ +ᵥ frameRect e₁ e₂ (-a) 0 (-b) b)) +
              c * Real.sqrt (f x₀ * a * b * n)) ≤
          heightReal φ (Y n) x₀

/-- **Lemma 7.5 in a frame** `(e₁, e₂)` with growth constant `c`: on an event of probability one, for `x₀ ∈ ℚ²`,
`a, b ∈ ℚ ∩ (0, ∞)` with `x₀ + frameRect e₁ e₂ (-a) 0 (-b) b ⊆ {f > f(x₀)/2}`, `yP ∈ x₀ + b e₂ + frameQuadrant (1, 1)`,
`yM ∈ x₀ - b e₂ + frameQuadrant (1, -1)` and `s` the minimum of `u_n` over the parallelogram, for all `n` large
`u_n(x₀) ≥ min(u_n(yP), u_n(yM), s + c √(f(x₀) a b n))` (eq. `eq:growth-estimate-result1` with
`ρ(t) = c √t`). -/
def FrameGrowth (φ : PlanarNorm) (e₁ e₂ : Plane) (c : ℝ) : Prop :=
  ∀ (U : Set Plane) (f : Plane → ℝ), IsOpen U → Bornology.IsBounded U → IsAdmissibleDensity U f →
  ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → Set Plane),
    (∀ n : ℕ, IsPoissonPointProcess P (X n) (poissonIntensity U fun x => (n : ℝ) * f x)) →
    ∀ᵐ ω ∂P, FrameGrowthAt φ U f (fun n => X n ω) e₁ e₂ c

/-- **Lemma 7.5 in a peeling frame, from its steps**, with `c = 1/(8κ)`. -/
theorem frameGrowth_of_steps (hcount : Lemma75CellCountStep.{u}) {φ : PlanarNorm} {e₁ e₂ : Plane}
    (hframe : IsPeelingFrame φ e₁ e₂) (he : cross e₁ e₂ ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ FrameGrowth.{u} φ e₁ e₂ c := by
  obtain ⟨κ, hκ, hcnt⟩ := hcount e₁ e₂ he
  refine ⟨1 / (8 * κ), by positivity, ?_⟩
  intro U f hU hUb hf Ω _ P _ X hX
  have hfin : ∀ᵐ ω ∂P, ∀ n, (X n ω).Finite := by
    refine ae_all_iff.2 fun n => ?_
    have := (hX n).ae_finite_inter MeasurableSet.univ (hf.poissonIntensity_lt_top hUb n _)
    simpa using this
  filter_upwards [hfin, hcnt U f hU hUb hf Ω P X hX] with ω hfinω hcω
  intro x₀ hx₀ a b ha hb hbox yP yM hyP hyM
  beta_reduce
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have hx₀box : x₀ ∈ x₀ +ᵥ frameRect e₁ e₂ (-a) 0 (-b) b :=
    mem_vadd_frameRect.2 ⟨0, 0, by linarith, le_rfl, by linarith, hb'.le, by simp⟩
  have hfx₀ : 0 < f x₀ := by have := (hbox hx₀box).2; linarith
  set d := Real.sqrt ((a : ℝ) * b) with hd
  have hdpos : 0 < d := Real.sqrt_pos.2 (by positivity)
  have hsf : 0 < Real.sqrt (f x₀) := Real.sqrt_pos.2 hfx₀
  have hlarge : ∀ᶠ n : ℕ in atTop, 4 ≤ d * Real.sqrt (f x₀) / κ * Real.sqrt n :=
    ((Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop
      (by positivity)).eventually_ge_atTop 4
  filter_upwards [hcω x₀ hx₀ a b ha hb hbox, hlarge] with n hn hq
  set A := X n ω with hAdef
  have hA : A.Finite := hfinω n
  set h := planarGrowthSide κ (f x₀) n with hhdef
  set h₁ := planarGrowthSide₁ κ a b (f x₀) n with hh₁def
  set h₂ := planarGrowthSide₂ κ a b (f x₀) n with hh₂def
  set m := planarGrowthDepth κ a b (f x₀) n with hmdef
  have hsqrt : 0 < Real.sqrt n := by
    rcases (Real.sqrt_nonneg (n : ℝ)).lt_or_eq with h' | h'
    · exact h'
    · rw [← h', mul_zero] at hq; norm_num at hq
  have hsqfn : Real.sqrt (f x₀ * n) = Real.sqrt (f x₀) * Real.sqrt n := Real.sqrt_mul hfx₀.le _
  have hh : 0 < h := by
    rw [hhdef, planarGrowthSide, hsqfn]
    positivity
  have hdh : d / h = d * Real.sqrt (f x₀) / κ * Real.sqrt n := by
    rw [hhdef, planarGrowthSide, hsqfn]
    field_simp
  have hfl1 : 1 ≤ ⌊d / h⌋₊ := Nat.le_floor (by rw [hdh]; push_cast; linarith)
  have hmcast : (m : ℝ) + 1 = ⌊d / h⌋₊ := by
    rw [hmdef, planarGrowthDepth, ← hd, ← hhdef, Nat.cast_sub hfl1, Nat.cast_one, sub_add_cancel]
  have hm1 : ((m : ℝ) + 1) * h ≤ d := by
    rw [hmcast]
    calc (⌊d / h⌋₊ : ℝ) * h ≤ (d / h) * h :=
          mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity)) hh.le
      _ = d := div_mul_cancel₀ _ hh.ne'
  have hm2 : d / h - 2 ≤ m := by
    have := Nat.lt_floor_add_one (d / h)
    rw [← hmcast] at this
    linarith
  have hh₁ : 0 < h₁ := by
    rw [hh₁def, planarGrowthSide₁, ← hhdef, ← hd]
    positivity
  have hh₂ : 0 < h₂ := by
    rw [hh₂def, planarGrowthSide₂, ← hhdef, ← hd]
    positivity
  have hmb : ((m : ℝ) + 1) * h₂ ≤ b := by
    rw [hh₂def, planarGrowthSide₂, ← hhdef, ← hd,
      show ((m : ℝ) + 1) * (b * h / d) = b * (((m : ℝ) + 1) * h) / d by ring, div_le_iff₀ hdpos]
    exact mul_le_mul_of_nonneg_left hm1 hb'.le
  set S := heightReal φ A '' (x₀ +ᵥ frameRect e₁ e₂ (-a) 0 (-b) b) with hS
  set s := sInf S with hsdef
  set K := ⌈s⌉₊ with hK
  have hbase : ∀ z ∈ planarGrowthRegion e₁ e₂ x₀ h₁ h₂ m, (K : ℕ∞) ≤ height φ A z := by
    intro z hz
    have hzbox : z ∈ x₀ +ᵥ frameRect e₁ e₂ (-a) 0 (-b) b := by
      obtain ⟨α, β, h1, h2, h3, rfl⟩ := hz
      have h3' := abs_lt.1 h3
      refine mem_vadd_frameRect.2 ⟨α, β, ?_, h2, by linarith [h3'.1], by linarith [h3'.2], rfl⟩
      have hma : ((m : ℝ) + 1) * h₁ ≤ a := by
        rw [hh₁def, planarGrowthSide₁, ← hhdef, ← hd,
          show ((m : ℝ) + 1) * (a * h / d) = a * (((m : ℝ) + 1) * h) / d by ring, div_le_iff₀ hdpos]
        exact mul_le_mul_of_nonneg_left hm1 ha'.le
      linarith
    have hsz : s ≤ heightReal φ A z :=
      csInf_le ⟨0, by rintro _ ⟨y, -, rfl⟩; exact Nat.cast_nonneg _⟩ ⟨z, hzbox, rfl⟩
    have hKz : K ≤ (height φ A z).toNat := Nat.ceil_le.2 hsz
    rw [← natCast_toNat_height hA z]
    exact_mod_cast hKz
  have hchain := planarGrowth_chain hframe hA hh₁ hh₂ m hmb K hyP hyM hbase
  set G := (planarGrowthGoodLevels e₁ e₂ A x₀ h₁ h₂ m).card with hGdef
  have hG : d / h / 8 ≤ G := by linarith
  rw [← natCast_toNat_height hA yP, ← natCast_toNat_height hA yM, ← natCast_toNat_height hA x₀] at hchain
  have hcm : ∀ a b : ℕ, ((min a b : ℕ) : ℕ∞) = min (a : ℕ∞) b := fun a b => Nat.mono_cast.map_min
  rw [← hcm, ← hcm] at hchain
  have hnat : min (min (height φ A yP).toNat (height φ A yM).toNat) (K + G) ≤ (height φ A x₀).toNat := by
    exact_mod_cast hchain
  have hreal : min (min (heightReal φ A yP) (heightReal φ A yM)) ((K : ℝ) + G) ≤ heightReal φ A x₀ := by
    simp only [heightReal]
    exact_mod_cast hnat
  have hsq : Real.sqrt (f x₀ * a * b * n) = d * Real.sqrt (f x₀) * Real.sqrt n := by
    rw [show f x₀ * (a : ℝ) * b * n = (a * b) * f x₀ * n by ring,
      Real.sqrt_mul (by positivity : (0 : ℝ) ≤ a * b * f x₀), Real.sqrt_mul (by positivity : (0 : ℝ) ≤ a * b)]
  have hgrowth : s + 1 / (8 * κ) * Real.sqrt (f x₀ * a * b * n) ≤ (K : ℝ) + G := by
    have hsK : s ≤ K := Nat.le_ceil s
    have : 1 / (8 * κ) * Real.sqrt (f x₀ * a * b * n) = d / h / 8 := by
      rw [hsq, hdh]
      field_simp
    linarith
  exact (min_le_min_left _ hgrowth).trans hreal

/-- **Lemma 7.5 from its steps**: the frame form for the standard
basis, a peeling frame when `Q_p = [0, ∞)²`, with `ρ(t) = c √t`. -/
theorem lemma75_of_steps (hlayer : Lemma75ConeLayerStep) (hcount : Lemma75CellCountStep.{u}) :
    Lemma75UnidirectionalGrowthStmt.{u} := by
  intro φ p hp hQ
  have hcr : cross (pt 1 0) (pt 0 1) ≠ 0 := by simp [cross]
  obtain ⟨c, hc, hgrowth⟩ := frameGrowth_of_steps hcount (isPeelingFrame_std hlayer hp hQ) hcr
  refine ⟨fun t => c * Real.sqrt t, fun t ht => mul_pos hc (Real.sqrt_pos.2 ht), ?_⟩
  intro U f hU hUb hf Ω _ P _ X hX
  filter_upwards [hgrowth U f hU hUb hf Ω P X hX] with ω hω
  intro x₀ hx₀ a b ha hb hbox yPP yPM hPP hPM
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have H := hω x₀ hx₀ a b ha hb
  rw [frameRect_std] at H
  have hPP' : yPP ∈ (x₀ + (b : ℝ) • pt 0 1) +ᵥ frameQuadrant (pt 1 0) (pt 0 1) 1 1 := by
    obtain ⟨h0, h1⟩ := PlanarNorm.lt_of_mem_vadd_interior_flatCone hQ hPP
    rw [mem_vadd_frameQuadrant_std]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, pt_zero, pt_one] at h0 h1 ⊢
    constructor <;> linarith
  have hPM' : yPM ∈ (x₀ - (b : ℝ) • pt 0 1) +ᵥ frameQuadrant (pt 1 0) (pt 0 1) 1 (-1) := by
    obtain ⟨h0, h1⟩ := PlanarNorm.lt_of_mem_vadd_neg_interior_facetCone hp hQ hPM
    rw [mem_vadd_frameQuadrant_std]
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, pt_zero, pt_one] at h0 h1 ⊢
    constructor <;> linarith
  filter_upwards [H hbox yPP yPM hPP' hPM'] with n hn
  have hsq : Real.sqrt (f x₀ * a * b * n) = Real.sqrt (f x₀) * Real.sqrt (a * b * n) := by
    rw [show f x₀ * (a : ℝ) * b * n = f x₀ * (a * b * n) by ring]
    exact Real.sqrt_mul' _ (by positivity)
  convert hn using 3
  simp only [hsq]
  ring

end ParetoPeeling
