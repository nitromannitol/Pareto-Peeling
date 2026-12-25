import ParetoPeeling.Defs.Plane

/-! # Pareto hulls, Pareto hull peeling, the height function, and supporting cones

Definitions of Sections 1 and 2 and of the subsection `subsec:domain-consistency` of the paper:

* `paretoHull φ A`: the Pareto hull `𝒫(A)` with respect to the norm `φ`;
* `peel φ A k`: the Pareto hull peeling `E_k(A)`, with the convention `peel φ A 0 = Set.univ`;
* `height φ A`: the height function `u_A = Σ_{k ≥ 1} 1_{int(E_k(A))}` (eq. `eq:height`),
  valued in `ℕ∞`, together with its real version `heightReal` and the rescaling `ū_n = n^{-1/2} u_n`
  (`rescaledHeight`);
* `IsParetoEfficient φ U`: `int(𝒫(Ū)) = U`;
* `IsConvexCone Q` and the set `supportingCones U x₀ = 𝒞(U, x₀)` of convex cones supporting `U` at `x₀`.

Durier's cone characterization of Pareto hulls (Theorem 2.1) is a theorem of the literature,
not a definition, and is not used here.
-/

open scoped Pointwise

namespace ParetoPeeling

/-- The **Pareto hull** of `A` with respect to the norm `φ`:
`𝒫(A) = {x ∈ ℝ² | ∀ y ≠ x, ∃ a ∈ A, φ(a - x) < φ(a - y)}`.

The paper states the definition for compact `A`; the formula makes sense for every `A ⊆ ℝ²` and is taken
verbatim. The paper's convention `𝒫(∅) = ∅` is not imposed: it holds for this formula, see
`paretoHull_empty`. -/
def paretoHull (φ : PlanarNorm) (A : Set Plane) : Set Plane :=
  {x | ∀ y, y ≠ x → ∃ a ∈ A, φ (a - x) < φ (a - y)}

/-- **Pareto hull peeling** `E_k(A)`: `E_1(A) = 𝒫(A)` and
`E_{k+1}(A) = 𝒫(A ∩ int(E_k(A)))`.

`peel φ A k = E_k(A)` for every `k ≥ 1`. The index `k = 0` is the convention `peel φ A 0 = Set.univ`
(not a set of the paper), which makes the recursion uniform: `A ∩ int(ℝ²) = A`, so
`peel φ A 1 = 𝒫(A) = E_1(A)` (`peel_one`). The paper states the definition for finite `A`; the formula is
taken verbatim for every `A`. -/
def peel (φ : PlanarNorm) (A : Set Plane) : ℕ → Set Plane
  | 0 => Set.univ
  | k + 1 => paretoHull φ (A ∩ interior (peel φ A k))

/-- The **height function** of Pareto hull peeling (paper eq. `eq:height`):
`u_A(x) = Σ_{k ≥ 1} 1_{int(E_k(A))}(x)`, the number of indices `k ≥ 1` with `x ∈ int(E_k(A))`, valued in
`ℕ∞` so that no junk value is used: the sum is a priori `+∞`-valued. Its finiteness for finite `A`
(`u_A ≤ #A`) is a lemma, not part of the definition. -/
noncomputable def height (φ : PlanarNorm) (A : Set Plane) (x : Plane) : ℕ∞ :=
  {k : ℕ | 1 ≤ k ∧ x ∈ interior (peel φ A k)}.encard

/-- The height function `u_A(x)` (`height`, paper eq. `eq:height`) as a real number.

`ENat.toNat` sends `⊤` to the junk value `0`. This value is not hit for the sets used in the paper: `u_A` is
evaluated on finite `A` (the Poisson process `X_{nf}` of finite intensity on the bounded set `U` is a.s.
finite), and `u_A ≤ #A < ∞` for finite `A` (a lemma, proved separately). -/
noncomputable def heightReal (φ : PlanarNorm) (A : Set Plane) (x : Plane) : ℝ :=
  ((height φ A x).toNat : ℝ)

/-- The **rescaled height function** `ū_n(x) = n^{-1/2} u_n(x)`, here for a general set
`A` in place of `X_{nf}`: `rescaledHeight φ n A x = n^{-1/2} u_A(x)`, with `u_A` = `heightReal φ A`.
For `n = 0`, `Real.rpow` gives `0^{-1/2} = 0`; the paper only uses `n ≥ 1` (`n ∈ ℕ`, `n → ∞`). -/
noncomputable def rescaledHeight (φ : PlanarNorm) (n : ℕ) (A : Set Plane) (x : Plane) : ℝ :=
  (n : ℝ) ^ (-(1 / 2 : ℝ)) * heightReal φ A x

/-- A set `U ⊆ ℝ²` is **Pareto efficient** with respect to `φ` if `int(𝒫(Ū)) = U`. -/
def IsParetoEfficient (φ : PlanarNorm) (U : Set Plane) : Prop :=
  interior (paretoHull φ (closure U)) = U

/-- `Q ⊆ ℝ²` is a **convex cone** (the notion used): `Q` is convex, contains
the origin, and is closed under multiplication by nonnegative scalars. These are exactly the carriers of
Mathlib's `PointedCone ℝ Plane`, see `isConvexCone_iff_exists_pointedCone`. -/
def IsConvexCone (Q : Set Plane) : Prop :=
  Convex ℝ Q ∧ (0 : Plane) ∈ Q ∧ ∀ c : ℝ, 0 ≤ c → ∀ x ∈ Q, c • x ∈ Q

/-- The set `𝒞(U, x₀)` of **convex cones supporting `U` at `x₀`**: a convex cone `Q`
supports `U` at `x₀` if `x₀ ∈ (x₀ + Q) ∩ Ū` and `(x₀ + Q) ∩ Ū ⊆ ∂U`.

The paper considers `x₀ ∈ ∂U` with `U` open, bounded and Pareto efficient; these are hypotheses of the
results using `𝒞(U, x₀)`, not part of the definition. -/
def supportingCones (U : Set Plane) (x₀ : Plane) : Set (Set Plane) :=
  {Q | IsConvexCone Q ∧ x₀ ∈ (x₀ +ᵥ Q) ∩ closure U ∧ (x₀ +ᵥ Q) ∩ closure U ⊆ frontier U}

/-! ### Basic properties -/

/-- `𝒫(∅) = ∅` (the convention holds for the formula of `paretoHull`). -/
@[simp] lemma paretoHull_empty (φ : PlanarNorm) : paretoHull φ ∅ = ∅ := by
  ext x
  simp only [paretoHull, Set.mem_setOf_eq, Set.mem_empty_iff_false, false_and, exists_false,
    imp_false, not_not, iff_false, not_forall]
  obtain ⟨y, hy⟩ := exists_ne x
  exact ⟨y, hy⟩

/-- Monotonicity of the Pareto hull (paper eq. `eq:monotonicity`):
`𝒫(A) ⊆ 𝒫(B)` if `A ⊆ B`. -/
lemma paretoHull_mono (φ : PlanarNorm) {A B : Set Plane} (h : A ⊆ B) :
    paretoHull φ A ⊆ paretoHull φ B := by
  intro x hx y hy
  obtain ⟨a, ha, hlt⟩ := hx y hy
  exact ⟨a, h ha, hlt⟩

/-- `A ⊆ 𝒫(A)`: for `x ∈ A` and `y ≠ x`, take `a = x`, so `φ(a - x) = 0 < φ(a - y)`. -/
lemma subset_paretoHull (φ : PlanarNorm) (A : Set Plane) : A ⊆ paretoHull φ A := by
  intro x hx y hy
  refine ⟨x, hx, ?_⟩
  have h0 : φ (x - x) = 0 := by simp
  have hne : φ (x - y) ≠ 0 := fun h => hy (sub_eq_zero.mp (φ.eq_zero_of_map_eq_zero h)).symm
  rw [h0]
  exact lt_of_le_of_ne (apply_nonneg φ.toSeminorm _) (Ne.symm hne)

@[simp] lemma peel_zero (φ : PlanarNorm) (A : Set Plane) : peel φ A 0 = Set.univ := rfl

lemma peel_succ (φ : PlanarNorm) (A : Set Plane) (k : ℕ) :
    peel φ A (k + 1) = paretoHull φ (A ∩ interior (peel φ A k)) := rfl

/-- `E_1(A) = 𝒫(A)`. -/
@[simp] lemma peel_one (φ : PlanarNorm) (A : Set Plane) : peel φ A 1 = paretoHull φ A := by
  simp [peel_succ]

/-- The peeling is nested: `E_{k+1}(A) ⊆ E_k(A)` (from the monotonicity `eq:monotonicity` of `𝒫`). -/
lemma peel_succ_subset (φ : PlanarNorm) (A : Set Plane) (k : ℕ) : peel φ A (k + 1) ⊆ peel φ A k := by
  induction k with
  | zero => exact Set.subset_univ _
  | succ k ih => exact paretoHull_mono φ (Set.inter_subset_inter_right A (interior_mono ih))

/-- The peeling `k ↦ E_k(A)` is antitone. -/
lemma peel_antitone (φ : PlanarNorm) (A : Set Plane) : Antitone (peel φ A) :=
  antitone_nat_of_succ_le (peel_succ_subset φ A)

/-- `E_{k+1}(∅) = ∅`. -/
@[simp] lemma peel_empty_succ (φ : PlanarNorm) (k : ℕ) : peel φ ∅ (k + 1) = ∅ := by
  simp [peel_succ]

/-- The height function of the empty set vanishes. -/
@[simp] lemma height_empty (φ : PlanarNorm) (x : Plane) : height φ ∅ x = 0 := by
  rw [height, Set.encard_eq_zero, Set.eq_empty_iff_forall_notMem]
  rintro k ⟨hk, hx⟩
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
  simp at hx

/-- A convex cone in the sense of `IsConvexCone` is exactly the carrier of a `PointedCone ℝ Plane`. -/
lemma isConvexCone_iff_exists_pointedCone (Q : Set Plane) :
    IsConvexCone Q ↔ ∃ K : PointedCone ℝ Plane, (K : Set Plane) = Q := by
  constructor
  · rintro ⟨hconv, h0, hsmul⟩
    have hadd : ∀ x ∈ Q, ∀ y ∈ Q, x + y ∈ Q := by
      intro x hx y hy
      have hmid : (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y ∈ Q :=
        hconv hx hy (by norm_num) (by norm_num) (by norm_num)
      have h2 := hsmul 2 (by norm_num) _ hmid
      rwa [smul_add, smul_smul, smul_smul, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_smul,
        one_smul] at h2
    let K : PointedCone ℝ Plane :=
      { carrier := Q
        add_mem' := fun hx hy => hadd _ hx _ hy
        zero_mem' := h0
        smul_mem' := fun c x hx => hsmul c c.2 x hx }
    exact ⟨K, rfl⟩
  · rintro ⟨K, rfl⟩
    refine ⟨K.convex, K.zero_mem, fun c hc x hx => ?_⟩
    exact K.smul_mem hc hx

/-- A halfspace `H_q = {x | ⟨q, x⟩ ≥ 0}` is a convex cone. -/
lemma isConvexCone_halfspace (q : Plane) : IsConvexCone (halfspace q) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x hx y hy a b ha hb _
    simp only [halfspace, Set.mem_setOf_eq, inner_add_right, inner_smul_right] at hx hy ⊢
    positivity
  · simp [halfspace]
  · intro c hc x hx
    simp only [halfspace, Set.mem_setOf_eq, inner_smul_right] at hx ⊢
    positivity

end ParetoPeeling
