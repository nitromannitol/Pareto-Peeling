import ParetoPeeling.Defs.Pareto

/-! # Nondominated sorting, `Q`-nondominated sorting and the longest chain (Section 3)

The objects of Section 3 of the paper.

* `CompLE x y`: the component-wise partial order `x ≤ y` (eq. `eq:component-wise-order`).
* `dominated A`: the set `𝒟(A)` of points dominated by a point of `A`.
* `ndsHull A j`: the nondominated sorting hulls `S_j(A)` (eq. `eq:nds-hulls`).
* `ndsDepth A x`: the depth function `s_A(x) = Σ_{n ≥ 1} 1_{int(S_n(A))}(x)` (eq. `eq:nds-depth`).
* `longestChain A`: the length `ℓ(A)` of a longest chain in `A`.
* `IsProperCone Q`: `Q` is a proper cone; `ConeLE Q x y`: the cone order `x ≤_Q y` (eq. `eq:cone-order`);
  `coneDominated Q A`, `qndsHull Q A j`, `qndsDepth Q A x`, `qLongestChain Q A`: `𝒟^Q(A)`, `S_j^Q(A)`,
  `s_A^Q(x)`, `ℓ^Q(A)`.
* `coordRectangles`: the bounded coordinate rectangles `𝓑`; `ndsSimplex v`: the simplex `S_v`.
* `IsExtremalPair Q w v`, `qLinearMap w v`: the extremal directions of a proper cone and the linear map
  `L_Q(aw + bv) = (a, b)` (eq. `eq:q-linear-map`).

Conventions.
* The paper defines nondominated sorting for a finite set `A` of distinct points; the formulas are taken
  verbatim for every `A : Set Plane` (the paper also applies them to infinite Poisson point sets).
* Depths and chain lengths are `ℕ∞`-valued, so no junk value is used: for infinite `A` they may be `⊤`.
* As for Pareto hull peeling (`peel`, Defs/Pareto.lean), the hulls carry the index convention `ndsHull A 0 = univ`, so
  that `ndsHull A j = S_j(A)` for `j ≥ 1` (`ndsHull_one`).

Remarks on the text.
* Section 3 states two identities: `s_A(x) = ℓ((-∞, x)² ∩ A)`, and eq. `eq:q-longest-chain`, `s_A^Q(x) = ℓ^Q((x - Q) ∩ A)`. They do
  not hold for every finite `A`. For `A = {x}`, `s_A^Q(x) = 0` (as `x ∉ int(x + Q)`) while `ℓ^Q((x - Q) ∩ A) = 1`:
  the second identity needs `x - int(Q)`. For `A = {(0,0), (1,0)}` and `x = (2,1)`, `s_A(x) = 1` (`(1,0) ∉ int(S_1(A))`) while
  `ℓ((-∞,x)² ∩ A) = 2` (`(0,0) ≤ (1,0)`): `s_A` counts chains whose consecutive differences lie in `int(Q)`, `ℓ^Q`
  counts `≤_Q`-chains. Both identities hold when no two points of `A` differ by a nonzero vector of `∂Q`, which holds
  a.s. for the Poisson point sets of the paper.
-/

open scoped InnerProductSpace

namespace ParetoPeeling

/-! ## Nondominated sorting (Section 3.1) -/

/-- The **component-wise partial order** on `ℝ²` (eq. `eq:component-wise-order`):
`x ≤ y ⟺ x₁ ≤ y₁ ∧ x₂ ≤ y₂`. A point `x'` *dominates* `x` if `x' ≤ x`. -/
def CompLE (x y : Plane) : Prop :=
  x 0 ≤ y 0 ∧ x 1 ≤ y 1

/-- The set `𝒟(A)` of all points of `ℝ²` **dominated** by some point of `A`. The convention
`𝒟(∅) = ∅` holds for the formula (`dominated_empty`). -/
def dominated (A : Set Plane) : Set Plane :=
  {x | ∃ x' ∈ A, CompLE x' x}

/-- The **nondominated sorting hulls** `S_j(A)` (eq. `eq:nds-hulls`): `S_1(A) = 𝒟(A)` and
`S_{j+1}(A) = 𝒟(A ∩ int(S_j(A)))`.

`ndsHull A j = S_j(A)` for every `j ≥ 1`. The index `j = 0` is the convention `ndsHull A 0 = Set.univ` (not a set of
the paper), which makes the recursion uniform: `A ∩ int(ℝ²) = A`, so `ndsHull A 1 = 𝒟(A) = S_1(A)` (`ndsHull_one`). -/
def ndsHull (A : Set Plane) : ℕ → Set Plane
  | 0 => Set.univ
  | j + 1 => dominated (A ∩ interior (ndsHull A j))

/-- The **nondominated sorting depth function** (eq. `eq:nds-depth`):
`s_A(x) = Σ_{n ≥ 1} 1_{int(S_n(A))}(x)`, the number of indices `n ≥ 1` with `x ∈ int(S_n(A))`, valued in `ℕ∞`.

This is the paper's version, with the interiors `int(S_n(A))`; by the paper's remark
on eq. `eq:nds-depth` it differs from the depth
of Calder-Esedoglu-Hero (which sums `1_{S_n(A)}`) and is lower semicontinuous. -/
noncomputable def ndsDepth (A : Set Plane) (x : Plane) : ℕ∞ :=
  {n : ℕ | 1 ≤ n ∧ x ∈ interior (ndsHull A n)}.encard

/-- The length `ℓ(A)` of a **longest chain** in `A`: a chain is a totally ordered subset
`{x_1 ≤ ⋯ ≤ x_n} ⊆ A` for the component-wise order, and `ℓ(A)` is the supremum of the cardinalities of the chains
contained in `A`, valued in `ℕ∞`. For finite `A` the supremum is attained, i.e. it is the length of a longest chain;
`ℓ(∅) = 0` (`longestChain_empty`). -/
noncomputable def longestChain (A : Set Plane) : ℕ∞ :=
  ⨆ (C : Set Plane) (_ : C ⊆ A) (_ : IsChain CompLE C), C.encard

/-! ## `Q`-nondominated sorting (Section 3.2) -/

/-- `Q ⊆ ℝ²` is a **proper cone** (following Boyd-Vandenberghe): a convex cone (`IsConvexCone`) which
is closed, has nonempty interior, and is pointed: `Q ∩ (-Q) = {0}`. -/
def IsProperCone (Q : Set Plane) : Prop :=
  IsConvexCone Q ∧ IsClosed Q ∧ (interior Q).Nonempty ∧ Q ∩ -Q = {0}

/-- The **cone order** `x ≤_Q y ⟺ y - x ∈ Q` induced by a cone `Q` (eq. `eq:cone-order`). It is a
partial order when `Q` is a proper cone; the definition is the formula, for every `Q`. -/
def ConeLE (Q : Set Plane) (x y : Plane) : Prop :=
  y - x ∈ Q

/-- The set `𝒟^Q(A) = ⋃_{x' ∈ A} {x ∈ ℝ² | x' ≤_Q x}` of **`Q`-dominated points**. -/
def coneDominated (Q A : Set Plane) : Set Plane :=
  ⋃ x' ∈ A, {x | ConeLE Q x' x}

/-- The **`Q`-nondominated sorting hulls** `S_j^Q(A)`: `S_1^Q(A) = 𝒟^Q(A)` and
`S_{j+1}^Q(A) = 𝒟^Q(A ∩ int(S_j^Q(A)))`, with the index convention `qndsHull Q A 0 = Set.univ` of `ndsHull`. -/
def qndsHull (Q A : Set Plane) : ℕ → Set Plane
  | 0 => Set.univ
  | j + 1 => coneDominated Q (A ∩ interior (qndsHull Q A j))

/-- The **`Q`-nondominated sorting depth function** `s_A^Q(x) = Σ_{n ≥ 1} 1_{int(S_n^Q(A))}(x)` ("defined entirely
analogously" to eq. `eq:nds-depth`), valued in `ℕ∞`. -/
noncomputable def qndsDepth (Q A : Set Plane) (x : Plane) : ℕ∞ :=
  {n : ℕ | 1 ≤ n ∧ x ∈ interior (qndsHull Q A n)}.encard

/-- The length `ℓ^Q(A)` of a longest **`Q`-chain** in `A`: the supremum of the
cardinalities of the subsets of `A` totally ordered by `≤_Q`, valued in `ℕ∞`. -/
noncomputable def qLongestChain (Q A : Set Plane) : ℕ∞ :=
  ⨆ (C : Set Plane) (_ : C ⊆ A) (_ : IsChain (ConeLE Q) C), C.encard

/-- The closed quadrant `[0, ∞)²`, the cone for which `≤_Q` is the component-wise order. -/
def nonnegQuadrant : Set Plane :=
  {x | 0 ≤ x 0 ∧ 0 ≤ x 1}

/-! ## Rectangles and the simplex `S_v` (Section 3.3) -/

/-- The set `𝓑` of **bounded coordinate rectangles** of `ℝ²`: the products `I × J` of two bounded
intervals of `ℝ` (`Set.OrdConnected`), of any type (open, closed, half-open, degenerate or empty). This is the widest
reading of "bounded coordinate rectangles"; it contains the closed squares `[x, x']` (`rect`) of
eq. `eq:notation-for-squares` used in the proof of Proposition 3.1. -/
def coordRectangles : Set (Set Plane) :=
  {B | ∃ I J : Set ℝ, I.OrdConnected ∧ J.OrdConnected ∧ Bornology.IsBounded I ∧ Bornology.IsBounded J ∧
    B = {z | z 0 ∈ I ∧ z 1 ∈ J}}

/-- The **simplex** `S_v = {x ∈ (-∞, 0]² | 1 + ⟨x, v⟩ ≥ 0}` for `v ∈ (0, ∞)²`; for such `v` it is the
triangle with right-angle corner at `0` and legs of lengths `1/v₁`, `1/v₂`. -/
def ndsSimplex (v : Plane) : Set Plane :=
  {x | x 0 ≤ 0 ∧ x 1 ≤ 0 ∧ 0 ≤ 1 + ⟪x, v⟫_ℝ}

/-! ## The change of variables `L_Q` (Section 3.4) -/

/-- `(w, v)` is a pair of **extremal directions** of the cone `Q`: `Q = {aw + bv | a, b ≥ 0}`.
The vectors are unit vectors, as in the identity `‖aw + bv‖² = a² + b² + 2ab⟨v, w⟩` behind
eq. `eq:operator-norm`. For a proper cone `Q` they form a basis of `ℝ²`; the paper does not say which of
the two extremal directions is `w`, so statements quantify over both orders. -/
def IsExtremalPair (Q : Set Plane) (w v : Plane) : Prop :=
  ‖w‖ = 1 ∧ ‖v‖ = 1 ∧ Q = {x | ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ x = a • w + b • v}

/-- The **linear map** `L_Q : ℝ² → ℝ²`, `L_Q(aw + bv) = (a, b)` (eq. `eq:q-linear-map`), for a pair
`(w, v)` of extremal directions of `Q`: `L_Q(x)` is the pair of coordinates of `x` in the basis `{w, v}`.

The value `0` when `x` is not of the form `aw + bv` is never hit when `{w, v}` is a basis (`w × v ≠ 0`, which holds
for the extremal directions of a proper cone); the coordinates are then unique, so the choice is the paper's
`(a, b)` (`qLinearMap_smul_add_smul`). -/
noncomputable def qLinearMap (w v : Plane) (x : Plane) : Plane :=
  open Classical in
  if h : ∃ ab : ℝ × ℝ, x = ab.1 • w + ab.2 • v then pt h.choose.1 h.choose.2 else 0

/-! ## Basic properties -/

section Basic

variable {Q A B : Set Plane}

@[simp] lemma dominated_empty : dominated ∅ = ∅ := by
  simp [dominated]

/-- `S_1(A) = 𝒟(A)`. -/
@[simp] lemma ndsHull_one (A : Set Plane) : ndsHull A 1 = dominated A := by
  simp [ndsHull]

/-- `S_1^Q(A) = 𝒟^Q(A)`. -/
@[simp] lemma qndsHull_one (Q A : Set Plane) : qndsHull Q A 1 = coneDominated Q A := by
  simp [qndsHull]

lemma longestChain_mono (h : A ⊆ B) : longestChain A ≤ longestChain B :=
  iSup_mono fun _ => iSup_mono' fun hC => ⟨hC.trans h, le_rfl⟩

lemma qLongestChain_mono (h : A ⊆ B) : qLongestChain Q A ≤ qLongestChain Q B :=
  iSup_mono fun _ => iSup_mono' fun hC => ⟨hC.trans h, le_rfl⟩

@[simp] lemma longestChain_empty : longestChain ∅ = 0 := by
  simp [longestChain]

@[simp] lemma qLongestChain_empty : qLongestChain Q ∅ = 0 := by
  simp [qLongestChain]

/-- For `Q = [0, ∞)²`, the cone order is the component-wise order. -/
lemma coneLE_nonnegQuadrant {x y : Plane} : ConeLE nonnegQuadrant x y ↔ CompLE x y := by
  simp [ConeLE, nonnegQuadrant, CompLE]

lemma coneDominated_nonnegQuadrant (A : Set Plane) : coneDominated nonnegQuadrant A = dominated A := by
  ext x
  simp [coneDominated, dominated, coneLE_nonnegQuadrant]

/-- `Q`-nondominated sorting for `Q = [0, ∞)²` is nondominated sorting. -/
lemma qndsHull_nonnegQuadrant (A : Set Plane) : qndsHull nonnegQuadrant A = ndsHull A := by
  funext j
  induction j with
  | zero => rfl
  | succ j ih => simp only [qndsHull, ndsHull, ih, coneDominated_nonnegQuadrant]

lemma qndsDepth_nonnegQuadrant (A : Set Plane) : qndsDepth nonnegQuadrant A = ndsDepth A := by
  funext x
  simp [qndsDepth, ndsDepth, qndsHull_nonnegQuadrant]

lemma qLongestChain_nonnegQuadrant (A : Set Plane) : qLongestChain nonnegQuadrant A = longestChain A := by
  have : ConeLE nonnegQuadrant = CompLE := by
    funext x y
    exact propext coneLE_nonnegQuadrant
  simp [qLongestChain, longestChain, this]

/-- The closed squares `[x, y]` (`rect`) are bounded coordinate rectangles. -/
lemma rect_mem_coordRectangles (x y : Plane) : rect x y ∈ coordRectangles :=
  ⟨Set.Icc (x 0) (y 0), Set.Icc (x 1) (y 1), Set.ordConnected_Icc, Set.ordConnected_Icc,
    Metric.isBounded_Icc _ _, Metric.isBounded_Icc _ _, by ext z; simp [rect, and_assoc]⟩

/-- `[0, ∞)²` is a proper cone (so `IsProperCone` is not vacuous). -/
lemma isProperCone_nonnegQuadrant : IsProperCone nonnegQuadrant := by
  have hc : ∀ i : Fin 2, Continuous fun x : Plane => x i := fun i => (EuclideanSpace.proj i).continuous
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro x hx y hy a b ha hb _
    simp only [nonnegQuadrant, Set.mem_setOf_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hx hy ⊢
    exact ⟨add_nonneg (mul_nonneg ha hx.1) (mul_nonneg hb hy.1),
      add_nonneg (mul_nonneg ha hx.2) (mul_nonneg hb hy.2)⟩
  · simp [nonnegQuadrant]
  · intro c hc x hx
    simp only [nonnegQuadrant, Set.mem_setOf_eq, PiLp.smul_apply, smul_eq_mul] at hx ⊢
    exact ⟨mul_nonneg hc hx.1, mul_nonneg hc hx.2⟩
  · exact (isClosed_le continuous_const (hc 0)).inter (isClosed_le continuous_const (hc 1))
  · refine ⟨pt 1 1, interior_maximal (t := {x : Plane | 0 < x 0 ∧ 0 < x 1}) ?_ ?_ (by simp)⟩
    · exact fun x hx => ⟨hx.1.le, hx.2.le⟩
    · exact (isOpen_lt continuous_const (hc 0)).inter (isOpen_lt continuous_const (hc 1))
  · ext x
    simp only [nonnegQuadrant, Set.mem_inter_iff, Set.mem_neg, Set.mem_setOf_eq, PiLp.neg_apply,
      Set.mem_singleton_iff]
    constructor
    · rintro ⟨⟨h0, h1⟩, h0', h1'⟩
      ext i
      fin_cases i
      · simp only [Fin.zero_eta, PiLp.zero_apply]; linarith
      · simp only [Fin.mk_one, PiLp.zero_apply]; linarith
    · rintro rfl
      simp

/-- `(e₁, e₂)` is a pair of extremal directions of `[0, ∞)²` (so `IsExtremalPair` is not vacuous). -/
lemma isExtremalPair_nonnegQuadrant : IsExtremalPair nonnegQuadrant (pt 1 0) (pt 0 1) := by
  refine ⟨by simp [pt, EuclideanSpace.norm_eq], by simp [pt, EuclideanSpace.norm_eq], ?_⟩
  ext x
  simp only [nonnegQuadrant, Set.mem_setOf_eq]
  constructor
  · rintro ⟨h0, h1⟩
    refine ⟨x 0, x 1, h0, h1, ?_⟩
    ext i
    fin_cases i <;> simp [pt]
  · rintro ⟨a, b, ha, hb, rfl⟩
    simp [pt, ha, hb]

end Basic

/-! ## The coordinates in the basis `{w, v}` -/

section LinearMap

variable {w v : Plane}

/-- Uniqueness of the coordinates in the basis `{w, v}`. -/
lemma eq_of_smul_add_smul_eq (h : cross w v ≠ 0) {a b a' b' : ℝ}
    (hx : a • w + b • v = a' • w + b' • v) : a = a' ∧ b = b' := by
  have h0 := congrArg (fun z : Plane => z 0) hx
  have h1 := congrArg (fun z : Plane => z 1) hx
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h0 h1
  unfold cross at h
  constructor
  · have : (a - a') * (w 0 * v 1 - w 1 * v 0) = 0 := by linear_combination v 1 * h0 - v 0 * h1
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right h)
  · have : (b - b') * (w 0 * v 1 - w 1 * v 0) = 0 := by linear_combination w 0 * h1 - w 1 * h0
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right h)

/-- Cramer's rule: the coordinates of `x` in the basis `{w, v}`. -/
lemma eq_cross_div_smul_add (h : cross w v ≠ 0) (x : Plane) :
    x = (cross x v / cross w v) • w + (cross w x / cross w v) • v := by
  unfold cross at h ⊢
  have h' : v 1 * w 0 - v 0 * w 1 ≠ 0 := by contrapose! h; linarith
  ext i
  fin_cases i <;> simp <;> field_simp <;> ring

/-- `L_Q(aw + bv) = (a, b)` (eq. `eq:q-linear-map`). -/
lemma qLinearMap_smul_add_smul (h : cross w v ≠ 0) (a b : ℝ) :
    qLinearMap w v (a • w + b • v) = pt a b := by
  have hex : ∃ ab : ℝ × ℝ, a • w + b • v = ab.1 • w + ab.2 • v := ⟨(a, b), rfl⟩
  rw [qLinearMap, dif_pos hex]
  obtain ⟨h1, h2⟩ := eq_of_smul_add_smul_eq h hex.choose_spec
  rw [← h1, ← h2]

/-- `L_Q` by Cramer's rule. -/
lemma qLinearMap_apply (h : cross w v ≠ 0) (x : Plane) :
    qLinearMap w v x = pt (cross x v / cross w v) (cross w x / cross w v) := by
  conv_lhs => rw [eq_cross_div_smul_add h x]
  exact qLinearMap_smul_add_smul h _ _

/-- `L_Q` preserves the order: `L_Q(x) ≤ L_Q(y) ⟺ x ≤_Q y`. -/
lemma compLE_qLinearMap_iff {Q : Set Plane} (hQ : IsExtremalPair Q w v) (h : cross w v ≠ 0) (x y : Plane) :
    CompLE (qLinearMap w v x) (qLinearMap w v y) ↔ ConeLE Q x y := by
  obtain ⟨-, -, rfl⟩ := hQ
  have hc0 : ∀ z : Plane, cross (y - x) z = cross y z - cross x z := fun z => by
    simp only [cross, PiLp.sub_apply]; ring
  have hc1 : ∀ z : Plane, cross z (y - x) = cross z y - cross z x := fun z => by
    simp only [cross, PiLp.sub_apply]; ring
  rw [qLinearMap_apply h, qLinearMap_apply h, CompLE, ConeLE]
  simp only [pt_zero, pt_one, Set.mem_setOf_eq]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨cross (y - x) v / cross w v, cross w (y - x) / cross w v, ?_, ?_,
      eq_cross_div_smul_add h (y - x)⟩
    · rw [hc0, sub_div]; linarith
    · rw [hc1, sub_div]; linarith
  · rintro ⟨a, b, ha, hb, hab⟩
    obtain ⟨rfl, rfl⟩ := eq_of_smul_add_smul_eq h ((eq_cross_div_smul_add h (y - x)).symm.trans hab)
    rw [hc0, sub_div] at ha
    rw [hc1, sub_div] at hb
    constructor <;> linarith

end LinearMap

end ParetoPeeling
