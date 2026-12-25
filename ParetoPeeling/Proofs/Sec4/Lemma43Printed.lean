import ParetoPeeling.Statements.Section2
import ParetoPeeling.Statements.Section4
import ParetoPeeling.Infra.NormGeometry
import ParetoPeeling.Infra.ParetoHull
import ParetoPeeling.Proofs.Sec1.Realization
import ParetoPeeling.Proofs.Sec2.Durier
import ParetoPeeling.Proofs.Sec4.Geometry
import ParetoPeeling.Steps.Sec1.Cor12
import ParetoPeeling.Steps.Sec3.Prop31
import ParetoPeeling.Steps.Sec4.Lemma43
import ParetoPeeling.Steps.Sec4.Prop46

/-! # Lemma 4.3 as printed is false

`not_lemma43BoundaryContinuityStmt : ¬ Lemma43BoundaryContinuityStmt` — the boundary Hölder estimate
`sup_{B(x₀, δ)} u_n ≤ A (sup_U f)^{1/2} √(δ n)` (eq. `eq:holder_estimate`)
fails, with positive probability for infinitely many `n`, when one threshold `N` is
required for all `δ ∈ (0, 1)` ("for all `n` sufficiently large and all `δ ∈ (0, 1)`"). The printed proof
bounds `limsup_n sup_{B(x₀,δ)} ū_n` for each fixed `δ`; the corrected form is
`Lemma43BoundaryContinuityCorrectedStmt`, proved in `ParetoPeeling.Proofs.Sec4.BoundaryContinuity`.

**Counterexample.** `φ = ℓ¹` (`Lemma23Counterexample.ellOne`), polyhedral (`isPolyhedral_ellOne`: its corner
points are `(±1, ±1)`); `U = (-1, 1)²`, Pareto efficient (Lemma 4.1, convex) and compatible with `φ`
(Proposition 4.5); `f ≡ 1`; `x₀ = (0, 1) ∈ ∂U`. Given the printed constant `a = A_{φ,U,x₀}`, put
`c = 1/(a² + 1)`, so that `a √c < 1`, and, for `n ≥ 2`, `δ = c/n`, `x = (0, 1 - δ) ∈ B(x₀, δ)`.
* If each of the four open quadrants at `x` meets a set `Y`, then `x ∈ int 𝒫_{ℓ¹}(Y)`, so `u_Y(x) ≥ 1`
  (`one_le_heightReal_ellOne_of_quadrants`): moving `x` in any direction strictly increases the `ℓ¹` distance to a
  point of one of the quadrants.
* Four closed rectangles in the four quadrants at `x` (`upperLeftRect`, `upperRightRect` of height `δ/4` in the
  strip `(-1, 1) × (1 - δ, 1)`, `lowerLeftRect`, `lowerRightRect` fixed) carry Poisson means `c/16, c/16, n/16,
  n/16`. By independence of the counts of the two disjoint upper rectangles and the void probabilities,
  `P(E_n) ≥ (1 - e^{-c/16})² - 2 e^{-n/16}` for the event `E_n` that all four rectangles meet `X_n`
  (`lower_bound`).
* On `E_n` the printed bound would give `1 ≤ u_n(x) ≤ a √(δ n) = a √c < 1`. So, if the printed statement held,
  almost surely `ω ∉ E_n` for all large `n`, hence `P(E_n) → 0` by dominated convergence
  (`tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure`), contradicting the lower bound.

The random model is the one of Theorem 1.1 (`thm11PoissonRealizationStep`, a Poisson process of intensity `n f` in
`U` for every `n` on one probability space of `Type u`); the statement quantifies over every coupling, so one
coupling suffices.
-/

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped InnerProductSpace ENNReal

namespace ParetoPeeling

universe u

namespace Lemma43Printed

open Lemma23Counterexample (ellOne ellOne_apply)

/-! ### The `ℓ¹` norm is polyhedral -/

/-- For `|p₁|, |p₂| ≤ 1`, `⟨p, q⟩ ≤ |q₁| + |q₂| = ℓ¹(q)`. -/
lemma inner_le_ellOne {p : Plane} (h0 : |p 0| ≤ 1) (h1 : |p 1| ≤ 1) (q : Plane) :
    ⟪p, q⟫_ℝ ≤ 1 * ellOne q := by
  rw [inner_eq_coord, ellOne_apply, one_mul]
  have e0 : p 0 * q 0 ≤ |q 0| :=
    calc p 0 * q 0 ≤ |p 0 * q 0| := le_abs_self _
      _ = |p 0| * |q 0| := abs_mul _ _
      _ ≤ 1 * |q 0| := mul_le_mul_of_nonneg_right h0 (abs_nonneg _)
      _ = |q 0| := one_mul _
  have e1 : p 1 * q 1 ≤ |q 1| :=
    calc p 1 * q 1 ≤ |p 1 * q 1| := le_abs_self _
      _ = |p 1| * |q 1| := abs_mul _ _
      _ ≤ 1 * |q 1| := mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
      _ = |q 1| := one_mul _
  linarith

/-- The coordinates of `p` are bounded by the dual norm `ℓ¹*(p)` (test `q = (±1, 0), (0, ±1)`). -/
lemma abs_coord_le_dualNorm (p : Plane) : |p 0| ≤ ellOne.dualNorm p ∧ |p 1| ≤ ellOne.dualNorm p := by
  have t1 := ellOne.inner_le_dualNorm_mul p (pt 1 0)
  have t2 := ellOne.inner_le_dualNorm_mul p (pt (-1) 0)
  have t3 := ellOne.inner_le_dualNorm_mul p (pt 0 1)
  have t4 := ellOne.inner_le_dualNorm_mul p (pt 0 (-1))
  simp only [inner_eq_coord, ellOne_apply, pt_zero, pt_one, abs_one, abs_zero, abs_neg, mul_one, mul_zero,
    add_zero, zero_add, mul_neg] at t1 t2 t3 t4
  exact ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩

/-- `ℓ¹*(s, t) = 1` for `|s| = |t| = 1`. -/
lemma dualNorm_ellOne_eq_one {s t : ℝ} (hs : |s| = 1) (ht : |t| = 1) : ellOne.dualNorm (pt s t) = 1 := by
  refine le_antisymm (PlanarNorm.dualNorm_le_of_forall
    (inner_le_ellOne (by rw [pt_zero, hs]) (by rw [pt_one, ht]))) ?_
  have := (abs_coord_le_dualNorm (pt s t)).1
  rwa [pt_zero, hs] at this

/-- The points `(±1, ±1)` are corner points of `{ℓ¹* = 1}`: `∂ℓ¹*(s, t)` contains `(s, 0)` and `(0, t)`. -/
lemma mem_cornerSet_ellOne {s t : ℝ} (hs : |s| = 1) (ht : |t| = 1) : pt s t ∈ ellOne.cornerSet := by
  have hd := dualNorm_ellOne_eq_one hs ht
  refine ⟨hd, fun hsub => ?_⟩
  rw [PlanarNorm.subdiff_dualNorm_eq hd] at hsub
  have hs0 : s ≠ 0 := by rintro rfl; simp at hs
  have h1 : pt s 0 ∈ {q : Plane | ellOne q = 1 ∧ ⟪pt s t, q⟫_ℝ = 1} := by
    refine ⟨by rw [ellOne_apply, pt_zero, pt_one, hs, abs_zero, add_zero], ?_⟩
    rw [inner_eq_coord, pt_zero, pt_zero, pt_one, pt_one, mul_zero, add_zero, ← abs_mul_abs_self s, hs,
      one_mul]
  have h2 : pt 0 t ∈ {q : Plane | ellOne q = 1 ∧ ⟪pt s t, q⟫_ℝ = 1} := by
    refine ⟨by rw [ellOne_apply, pt_zero, pt_one, ht, abs_zero, zero_add], ?_⟩
    rw [inner_eq_coord, pt_zero, pt_zero, pt_one, pt_one, mul_zero, zero_add, ← abs_mul_abs_self t, ht,
      one_mul]
  have h12 := congrArg (fun q : Plane => q 0) (hsub h1 h2)
  simp only [pt_zero] at h12
  exact hs0 h12

/-- A corner point `p` of `{ℓ¹* = 1}` has `|p_i| = 1` (coordinate-free form, used for `i = 0, 1`): if `|p_i| < 1`,
every `q ∈ ∂ℓ¹*(p)` has `q_i = 0` and `p_j q_j = 1`, so `∂ℓ¹*(p)` is a singleton. -/
lemma abs_eq_one_of_mem_cornerSet_aux {p : Plane} (hp : p ∈ ellOne.cornerSet) (i j : Fin 2)
    (hφ : ∀ q : Plane, ellOne q = |q i| + |q j|) (hin : ∀ q : Plane, ⟪p, q⟫_ℝ = p i * q i + p j * q j)
    (hext : ∀ q q' : Plane, q i = q' i → q j = q' j → q = q') (hpi : |p i| ≤ 1) (hpj : |p j| ≤ 1) :
    |p i| = 1 := by
  by_contra hne
  have hlt : |p i| < 1 := lt_of_le_of_ne hpi hne
  obtain ⟨hd, hns⟩ := hp
  apply hns
  rw [PlanarNorm.subdiff_dualNorm_eq hd]
  have key : ∀ q : Plane, ellOne q = 1 → ⟪p, q⟫_ℝ = 1 → q i = 0 ∧ p j * q j = 1 := by
    intro q hq1 hq2
    rw [hφ] at hq1
    rw [hin] at hq2
    have e1 : p i * q i ≤ |p i| * |q i| := by rw [← abs_mul]; exact le_abs_self _
    have e2 : p j * q j ≤ |q j| :=
      calc p j * q j ≤ |p j * q j| := le_abs_self _
        _ = |p j| * |q j| := abs_mul _ _
        _ ≤ 1 * |q j| := mul_le_mul_of_nonneg_right hpj (abs_nonneg _)
        _ = |q j| := one_mul _
    have hqi : |q i| = 0 := by
      by_contra h0
      have hpos : 0 < |q i| := lt_of_le_of_ne (abs_nonneg _) (Ne.symm h0)
      have : |p i| * |q i| < |q i| := mul_lt_of_lt_one_left hpos hlt
      linarith
    have hqi' : q i = 0 := abs_eq_zero.mp hqi
    refine ⟨hqi', ?_⟩
    rw [hqi', mul_zero, zero_add] at hq2
    exact hq2
  intro q hq q' hq'
  obtain ⟨h1, h2⟩ := key q hq.1 hq.2
  obtain ⟨h1', h2'⟩ := key q' hq'.1 hq'.2
  have hpj0 : p j ≠ 0 := by
    intro h
    rw [h, zero_mul] at h2
    exact zero_ne_one h2
  exact hext q q' (h1.trans h1'.symm) (mul_left_cancel₀ hpj0 (h2.trans h2'.symm))

/-- The corner points of `{ℓ¹* = 1}` are among `(±1, ±1)`. -/
lemma cornerSet_ellOne_subset :
    ellOne.cornerSet ⊆ {pt 1 1, pt 1 (-1), pt (-1) 1, pt (-1) (-1)} := by
  intro p hp
  obtain ⟨h0, h1⟩ := abs_coord_le_dualNorm p
  rw [hp.1] at h0 h1
  have e0 : |p 0| = 1 := abs_eq_one_of_mem_cornerSet_aux hp 0 1 (fun q => ellOne_apply q)
    (fun q => inner_eq_coord p q) (fun q q' a b => plane_ext_iff.2 ⟨a, b⟩) h0 h1
  have e1 : |p 1| = 1 := abs_eq_one_of_mem_cornerSet_aux hp 1 0 (fun q => by rw [ellOne_apply, add_comm])
    (fun q => by rw [inner_eq_coord, add_comm]) (fun q q' a b => plane_ext_iff.2 ⟨b, a⟩) h1 h0
  have hp' : p = pt (p 0) (p 1) := plane_ext_iff.2 ⟨rfl, rfl⟩
  rcases (abs_eq zero_le_one).1 e0 with a | a <;> rcases (abs_eq zero_le_one).1 e1 with b | b <;>
    rw [hp', a, b] <;> simp

/-- The sign `±1` of a real number (`+1` at `0`). -/
noncomputable def signOne (x : ℝ) : ℝ := if 0 ≤ x then 1 else -1

lemma abs_signOne (x : ℝ) : |signOne x| = 1 := by
  unfold signOne; split_ifs <;> simp

lemma mul_signOne (x : ℝ) : x * signOne x = |x| := by
  unfold signOne
  split_ifs with h
  · rw [mul_one, abs_of_nonneg h]
  · rw [mul_neg_one, abs_of_neg (not_le.1 h)]

/-- The `ℓ¹` norm is polyhedral (Definition 2.1): `𝒩* ⊆ {(±1, ±1)}`
is finite and the facet cone of `(sign q₁, sign q₂)` contains `q`. -/
theorem isPolyhedral_ellOne : ellOne.IsPolyhedral := by
  refine ⟨(Set.toFinite _).subset cornerSet_ellOne_subset, ?_⟩
  refine Set.eq_univ_of_forall fun q => Set.mem_iUnion₂.2
    ⟨pt (signOne (q 0)) (signOne (q 1)), mem_cornerSet_ellOne (abs_signOne _) (abs_signOne _), ?_⟩
  rw [PlanarNorm.mem_facetCone_iff, inner_eq_coord, ellOne_apply, pt_zero, pt_one, mul_signOne,
    mul_signOne]

/-! ### Points of the `ℓ¹` Pareto hull -/

/-- If each of the four open quadrants at `x` contains a point of `A`, then `x ∈ 𝒫_{ℓ¹}(A)`: a point `y` no
farther than `x` from those four points satisfies `y₁ + y₂ = x₁ + x₂` and `y₁ - y₂ = x₁ - x₂`. -/
lemma mem_paretoHull_ellOne_of_quadrants {A : Set Plane} {x a b c d : Plane}
    (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A) (hd : d ∈ A)
    (ha0 : x 0 < a 0) (ha1 : x 1 < a 1) (hb0 : b 0 < x 0) (hb1 : x 1 < b 1)
    (hc0 : c 0 < x 0) (hc1 : c 1 < x 1) (hd0 : x 0 < d 0) (hd1 : d 1 < x 1) :
    x ∈ paretoHull ellOne A := by
  intro y hyx
  by_contra hcon
  simp only [not_exists, not_and, not_lt] at hcon
  have h1 := hcon a ha
  have h2 := hcon b hb
  have h3 := hcon c hc
  have h4 := hcon d hd
  simp only [ellOne_apply, PiLp.sub_apply] at h1 h2 h3 h4
  rw [abs_of_pos (sub_pos.2 ha0), abs_of_pos (sub_pos.2 ha1)] at h1
  rw [abs_of_neg (sub_neg.2 hb0), abs_of_pos (sub_pos.2 hb1)] at h2
  rw [abs_of_neg (sub_neg.2 hc0), abs_of_neg (sub_neg.2 hc1)] at h3
  rw [abs_of_pos (sub_pos.2 hd0), abs_of_neg (sub_neg.2 hd1)] at h4
  have := le_abs_self (a 0 - y 0); have := le_abs_self (a 1 - y 1)
  have := neg_le_abs (b 0 - y 0); have := le_abs_self (b 1 - y 1)
  have := neg_le_abs (c 0 - y 0); have := neg_le_abs (c 1 - y 1)
  have := le_abs_self (d 0 - y 0); have := neg_le_abs (d 1 - y 1)
  exact hyx (plane_ext_iff.2 ⟨by linarith, by linarith⟩)

/-- The four-quadrant condition is open, so it gives `x ∈ int 𝒫_{ℓ¹}(A)`. -/
lemma mem_interior_paretoHull_ellOne_of_quadrants {A : Set Plane} {x a b c d : Plane}
    (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A) (hd : d ∈ A)
    (ha0 : x 0 < a 0) (ha1 : x 1 < a 1) (hb0 : b 0 < x 0) (hb1 : x 1 < b 1)
    (hc0 : c 0 < x 0) (hc1 : c 1 < x 1) (hd0 : x 0 < d 0) (hd1 : d 1 < x 1) :
    x ∈ interior (paretoHull ellOne A) := by
  have hcont : ∀ i : Fin 2, Continuous fun z : Plane => z i := fun i => (EuclideanSpace.proj i).continuous
  refine mem_interior.2 ⟨{z | z 0 < a 0} ∩ {z | z 1 < a 1} ∩ {z | b 0 < z 0} ∩ {z | z 1 < b 1} ∩
    {z | c 0 < z 0} ∩ {z | c 1 < z 1} ∩ {z | z 0 < d 0} ∩ {z | d 1 < z 1}, fun z hz => ?_, ?_,
    ⟨⟨⟨⟨⟨⟨⟨ha0, ha1⟩, hb0⟩, hb1⟩, hc0⟩, hc1⟩, hd0⟩, hd1⟩⟩
  · obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩ := hz
    exact mem_paretoHull_ellOne_of_quadrants ha hb hc hd h1 h2 h3 h4 h5 h6 h7 h8
  · exact ((((((((isOpen_lt (hcont 0) continuous_const).inter (isOpen_lt (hcont 1) continuous_const)).inter
      (isOpen_lt continuous_const (hcont 0))).inter (isOpen_lt (hcont 1) continuous_const)).inter
      (isOpen_lt continuous_const (hcont 0))).inter (isOpen_lt continuous_const (hcont 1))).inter
      (isOpen_lt (hcont 0) continuous_const)).inter (isOpen_lt continuous_const (hcont 1)))

/-- The four-quadrant condition gives `u_A(x) ≥ 1` for finite `A`. -/
lemma one_le_heightReal_ellOne_of_quadrants {A : Set Plane} (hA : A.Finite) {x a b c d : Plane}
    (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A) (hd : d ∈ A)
    (ha0 : x 0 < a 0) (ha1 : x 1 < a 1) (hb0 : b 0 < x 0) (hb1 : x 1 < b 1)
    (hc0 : c 0 < x 0) (hc1 : c 1 < x 1) (hd0 : x 0 < d 0) (hd1 : d 1 < x 1) :
    1 ≤ heightReal ellOne A x := by
  have h := (mem_interior_paretoHull_iff_one_le_height (φ := ellOne) A x).1
    (mem_interior_paretoHull_ellOne_of_quadrants ha hb hc hd ha0 ha1 hb0 hb1 hc0 hc1 hd0 hd1)
  rw [← natCast_toNat_height hA x] at h
  have h' : 1 ≤ (height ellOne A x).toNat := by exact_mod_cast h
  unfold heightReal
  exact_mod_cast h'

/-! ### The boundary point `x₀ = (0, 1)` -/

lemma dist_pt_zero_pt_zero (s t : ℝ) : dist (pt 0 s) (pt 0 t) = |s - t| := by
  simp [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, Real.sqrt_sq_eq_abs]

lemma pt_zero_one_mem_frontier : pt 0 1 ∈ frontier openSquare := by
  rw [isOpen_openSquare.frontier_eq]
  refine ⟨Metric.mem_closure_iff.2 fun ε hε => ⟨pt 0 (1 - min ε 1 / 2), ?_, ?_⟩, fun h => ?_⟩
  · have h1 : 0 < min ε 1 := lt_min hε one_pos
    have h2 : min ε 1 ≤ 1 := min_le_right _ _
    simp only [openSquare, mem_setOf_eq, mem_Ioo, pt_zero, pt_one]
    exact ⟨⟨by norm_num, by norm_num⟩, by linarith, by linarith⟩
  · have h1 : 0 < min ε 1 := lt_min hε one_pos
    have h2 : min ε 1 ≤ ε := min_le_left _ _
    rw [dist_pt_zero_pt_zero, abs_of_pos (by linarith)]
    linarith
  · simp only [openSquare, mem_setOf_eq, mem_Ioo, pt_one] at h
    exact lt_irrefl _ h.2.2

/-! ### Four rectangles in the four quadrants at `(0, 1 - h)` -/

/-- The rectangle `[-1/2, -1/4] × [1 - h/2, 1 - h/4]`, in the upper left quadrant at `(0, 1 - h)` and in the
strip `(-1, 1) × (1 - h, 1)` (the region near `x₀ = (0, 1)`). -/
noncomputable def upperLeftRect (h : ℝ) : Set Plane := rect (pt (-1 / 2) (1 - h / 2)) (pt (-1 / 4) (1 - h / 4))

/-- The rectangle `[1/4, 1/2] × [1 - h/2, 1 - h/4]`, in the upper right quadrant at `(0, 1 - h)`. -/
noncomputable def upperRightRect (h : ℝ) : Set Plane := rect (pt (1 / 4) (1 - h / 2)) (pt (1 / 2) (1 - h / 4))

/-- The rectangle `[-1/2, -1/4]²`, in the lower left quadrant at `(0, 1 - h)` for `h < 1`. -/
noncomputable def lowerLeftRect : Set Plane := rect (pt (-1 / 2) (-1 / 2)) (pt (-1 / 4) (-1 / 4))

/-- The rectangle `[1/4, 1/2] × [-1/2, -1/4]`, in the lower right quadrant at `(0, 1 - h)` for `h < 1`. -/
noncomputable def lowerRightRect : Set Plane := rect (pt (1 / 4) (-1 / 2)) (pt (1 / 2) (-1 / 4))

/-- The event that a point set `Y` meets each of the four rectangles at `(0, 1 - h)`; it forces
`u_Y(0, 1 - h) ≥ 1` (`one_le_heightReal_of_quadEvent`), against the printed bound of Lemma 4.3
 for `h = c/n`. -/
def QuadEvent (Y : Set Plane) (h : ℝ) : Prop :=
  (Y ∩ upperLeftRect h).encard ≠ 0 ∧ (Y ∩ upperRightRect h).encard ≠ 0 ∧
    (Y ∩ lowerLeftRect).encard ≠ 0 ∧ (Y ∩ lowerRightRect).encard ≠ 0

lemma one_le_heightReal_of_quadEvent {Y : Set Plane} (hY : Y.Finite) {h : ℝ} (hh0 : 0 < h) (hh1 : h < 1)
    (hE : QuadEvent Y h) : 1 ≤ heightReal ellOne Y (pt 0 (1 - h)) := by
  obtain ⟨hUL, hUR, hLL, hLR⟩ := hE
  obtain ⟨b, hbY, hbR⟩ := Set.encard_ne_zero.1 hUL
  obtain ⟨a, haY, haR⟩ := Set.encard_ne_zero.1 hUR
  obtain ⟨c, hcY, hcR⟩ := Set.encard_ne_zero.1 hLL
  obtain ⟨d, hdY, hdR⟩ := Set.encard_ne_zero.1 hLR
  simp only [upperLeftRect, upperRightRect, lowerLeftRect, lowerRightRect, rect, mem_setOf_eq, pt_zero,
    pt_one] at haR hbR hcR hdR
  refine one_le_heightReal_ellOne_of_quadrants hY haY hbY hcY hdY ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    simp only [pt_zero, pt_one] <;> linarith [haR.1, haR.2.2.1, hbR.2.1, hbR.2.2.1, hcR.2.1, hcR.2.2.2,
      hdR.1, hdR.2.2.2]

lemma rect_subset_openSquare {lo hi : Plane} (h1 : -1 < lo 0) (h2 : hi 0 < 1) (h3 : -1 < lo 1)
    (h4 : hi 1 < 1) : rect lo hi ⊆ openSquare := by
  rintro z ⟨hz1, hz2, hz3, hz4⟩
  exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

lemma disjoint_upperLeftRect_upperRightRect (h : ℝ) : Disjoint (upperLeftRect h) (upperRightRect h) := by
  rw [Set.disjoint_left]
  intro z hz1 hz2
  simp only [upperLeftRect, upperRightRect, rect, mem_setOf_eq, pt_zero, pt_one] at hz1 hz2
  linarith [hz1.2.1, hz2.1]

/-! ### Poisson means and void probabilities -/

lemma intensity_rect (n : ℕ) {lo hi : Plane} (hsub : rect lo hi ⊆ openSquare) :
    poissonIntensity openSquare (fun _ => (n : ℝ) * 1) (rect lo hi) = ENNReal.ofReal n * volume (rect lo hi) := by
  rw [poissonIntensity_apply _ _ (isClosed_rect lo hi).measurableSet, inter_eq_left.2 hsub, setLIntegral_const,
    mul_one]

lemma toReal_intensity_rect (n : ℕ) {lo hi : Plane} (hsub : rect lo hi ⊆ openSquare) (h0 : lo 0 ≤ hi 0)
    (h1 : lo 1 ≤ hi 1) :
    (poissonIntensity openSquare (fun _ => (n : ℝ) * 1) (rect lo hi)).toReal =
      n * ((hi 0 - lo 0) * (hi 1 - lo 1)) := by
  rw [intensity_rect n hsub, volume_rect, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (Nat.cast_nonneg n), ENNReal.toReal_ofReal (sub_nonneg.2 h0),
    ENNReal.toReal_ofReal (sub_nonneg.2 h1)]

section Probability

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Y : Ω → Set Plane} {n : ℕ}

lemma measure_void_rect (hY : IsPoissonPointProcess P Y (poissonIntensity openSquare fun _ => (n : ℝ) * 1))
    {lo hi : Plane} {m : ℝ} (hsub : rect lo hi ⊆ openSquare) (h0 : lo 0 ≤ hi 0) (h1 : lo 1 ≤ hi 1)
    (hm : (n : ℝ) * ((hi 0 - lo 0) * (hi 1 - lo 1)) = m) :
    P {ω | (Y ω ∩ rect lo hi).encard = 0} = ENNReal.ofReal (Real.exp (-m)) := by
  have hv := hY.measure_inter_eq_empty (isClosed_rect lo hi).measurableSet
    (isAdmissibleDensity_one.poissonIntensity_lt_top isBounded_openSquare n _)
  rw [toReal_intensity_rect n hsub h0 h1, hm] at hv
  simpa only [Set.encard_eq_zero] using hv

lemma measurableSet_quadEvent
    (hY : IsPoissonPointProcess P Y (poissonIntensity openSquare fun _ => (n : ℝ) * 1)) (h : ℝ) :
    MeasurableSet {ω | QuadEvent (Y ω) h} := by
  have hm : ∀ B : Set Plane, MeasurableSet B → MeasurableSet {ω | (Y ω ∩ B).encard ≠ 0} := fun B hB =>
    hY.measurable_encard_inter B hB (isAdmissibleDensity_one.poissonIntensity_lt_top isBounded_openSquare n B)
      (MeasurableSet.of_discrete : MeasurableSet ({0}ᶜ : Set ℕ∞))
  exact (hm _ (isClosed_rect _ _).measurableSet).inter ((hm _ (isClosed_rect _ _).measurableSet).inter
    ((hm _ (isClosed_rect _ _).measurableSet).inter (hm _ (isClosed_rect _ _).measurableSet)))

/-- **The lower bound** `P(E_n) ≥ (1 - e^{-nh/16})² - 2 e^{-n/16}` for the event `E_n = QuadEvent X_n h`: the
counts of the two disjoint upper rectangles (means `nh/16`) are independent, and the lower rectangles (means `n/16`)
are void with probability `e^{-n/16}`. -/
lemma lower_bound (hY : IsPoissonPointProcess P Y (poissonIntensity openSquare fun _ => (n : ℝ) * 1)) {h : ℝ}
    (hh0 : 0 < h) (hh1 : h < 1) :
    (1 - ENNReal.ofReal (Real.exp (-(n * (h / 16))))) * (1 - ENNReal.ofReal (Real.exp (-(n * (h / 16))))) ≤
      P {ω | QuadEvent (Y ω) h} + ENNReal.ofReal (Real.exp (-(n * (1 / 16)))) +
        ENNReal.ofReal (Real.exp (-(n * (1 / 16)))) := by
  haveI := hY.isProbabilityMeasure
  have hfin : ∀ B, poissonIntensity openSquare (fun _ => (n : ℝ) * 1) B < ∞ := fun B =>
    isAdmissibleDensity_one.poissonIntensity_lt_top isBounded_openSquare n B
  have hm0 : ∀ B : Set Plane, MeasurableSet B → MeasurableSet {ω | (Y ω ∩ B).encard = 0} := fun B hB =>
    hY.measurable_encard_inter B hB (hfin B) (MeasurableSet.of_discrete : MeasurableSet ({0} : Set ℕ∞))
  have hULs : upperLeftRect h ⊆ openSquare := rect_subset_openSquare (by simp only [pt_zero]; norm_num)
    (by simp only [pt_zero]; norm_num) (by simp only [pt_one]; linarith) (by simp only [pt_one]; linarith)
  have hURs : upperRightRect h ⊆ openSquare := rect_subset_openSquare (by simp only [pt_zero]; norm_num)
    (by simp only [pt_zero]; norm_num) (by simp only [pt_one]; linarith) (by simp only [pt_one]; linarith)
  have vUL : P {ω | (Y ω ∩ upperLeftRect h).encard = 0} = ENNReal.ofReal (Real.exp (-(n * (h / 16)))) :=
    measure_void_rect hY hULs (by simp only [pt_zero]; norm_num) (by simp only [pt_one]; linarith)
      (by simp only [pt_zero, pt_one]; ring)
  have vUR : P {ω | (Y ω ∩ upperRightRect h).encard = 0} = ENNReal.ofReal (Real.exp (-(n * (h / 16)))) :=
    measure_void_rect hY hURs (by simp only [pt_zero]; norm_num) (by simp only [pt_one]; linarith)
      (by simp only [pt_zero, pt_one]; ring)
  have vLL : P {ω | (Y ω ∩ lowerLeftRect).encard = 0} = ENNReal.ofReal (Real.exp (-(n * (1 / 16)))) :=
    measure_void_rect hY (rect_subset_openSquare (by simp only [pt_zero]; norm_num)
      (by simp only [pt_zero]; norm_num) (by simp only [pt_one]; norm_num) (by simp only [pt_one]; norm_num))
      (by simp only [pt_zero]; norm_num) (by simp only [pt_one]; norm_num) (by simp only [pt_zero, pt_one]; ring)
  have vLR : P {ω | (Y ω ∩ lowerRightRect).encard = 0} = ENNReal.ofReal (Real.exp (-(n * (1 / 16)))) :=
    measure_void_rect hY (rect_subset_openSquare (by simp only [pt_zero]; norm_num)
      (by simp only [pt_zero]; norm_num) (by simp only [pt_one]; norm_num) (by simp only [pt_one]; norm_num))
      (by simp only [pt_zero]; norm_num) (by simp only [pt_one]; norm_num) (by simp only [pt_zero, pt_one]; ring)
  have nUL : P {ω | (Y ω ∩ upperLeftRect h).encard ≠ 0} = 1 - ENNReal.ofReal (Real.exp (-(n * (h / 16)))) := by
    rw [← vUL, ← prob_compl_eq_one_sub (hm0 (upperLeftRect h) (isClosed_rect _ _).measurableSet)]
    rfl
  have nUR : P {ω | (Y ω ∩ upperRightRect h).encard ≠ 0} = 1 - ENNReal.ofReal (Real.exp (-(n * (h / 16)))) := by
    rw [← vUR, ← prob_compl_eq_one_sub (hm0 (upperRightRect h) (isClosed_rect _ _).measurableSet)]
    rfl
  have hind := hY.iIndepFun_encard_inter 2 ![upperLeftRect h, upperRightRect h]
    (fun i => by fin_cases i <;> exact (isClosed_rect _ _).measurableSet) (fun i => hfin _) (by
      intro i j hij
      fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · exact disjoint_upperLeftRect_upperRightRect h
      · exact (disjoint_upperLeftRect_upperRightRect h).symm
      · exact absurd rfl hij)
  have hmul := (hind.indepFun (show (0 : Fin 2) ≠ 1 by decide)).measure_inter_preimage_eq_mul
    ({0}ᶜ : Set ℕ∞) ({0}ᶜ : Set ℕ∞) MeasurableSet.of_discrete MeasurableSet.of_discrete
  have hS : P ({ω | (Y ω ∩ upperLeftRect h).encard ≠ 0} ∩ {ω | (Y ω ∩ upperRightRect h).encard ≠ 0}) =
      P {ω | (Y ω ∩ upperLeftRect h).encard ≠ 0} * P {ω | (Y ω ∩ upperRightRect h).encard ≠ 0} :=
    hmul
  rw [nUL, nUR] at hS
  have hsub : {ω | (Y ω ∩ upperLeftRect h).encard ≠ 0} ∩ {ω | (Y ω ∩ upperRightRect h).encard ≠ 0} ⊆
      {ω | QuadEvent (Y ω) h} ∪ {ω | (Y ω ∩ lowerLeftRect).encard = 0} ∪
        {ω | (Y ω ∩ lowerRightRect).encard = 0} := by
    rintro ω ⟨h1, h2⟩
    by_cases h3 : (Y ω ∩ lowerLeftRect).encard = 0
    · exact Or.inl (Or.inr h3)
    by_cases h4 : (Y ω ∩ lowerRightRect).encard = 0
    · exact Or.inr h4
    exact Or.inl (Or.inl ⟨h1, h2, h3, h4⟩)
  have key := (measure_mono (μ := P) hsub).trans
    ((measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl))
  rw [vLL, vLR, hS] at key
  exact key

end Probability

/-! ### The counterexample -/

/-- The constant `c = 1/(a² + 1)` satisfies `a √c < 1`. -/
lemma mul_sqrt_lt_one {a : ℝ} (ha : 0 < a) : a * Real.sqrt (1 / (a ^ 2 + 1)) < 1 := by
  have h1 : 1 / (a ^ 2 + 1) < (1 / a) ^ 2 := by
    rw [div_pow, one_pow]
    exact one_div_lt_one_div_of_lt (by positivity) (by linarith)
  have h2 : Real.sqrt (1 / (a ^ 2 + 1)) < 1 / a := (Real.sqrt_lt' (by positivity)).2 h1
  calc a * Real.sqrt (1 / (a ^ 2 + 1)) < a * (1 / a) := mul_lt_mul_of_pos_left h2 ha
    _ = 1 := by field_simp

/-- `sup_U f = 1` for `f ≡ 1` on `U = (-1, 1)²`. -/
lemma sSup_image_one : sSup ((fun _ : Plane => (1 : ℝ)) '' openSquare) = 1 := by
  rw [Set.Nonempty.image_const ⟨0, by simp [openSquare]⟩, csSup_singleton]

end Lemma43Printed

open Lemma43Printed Lemma23Counterexample in
/-- **Lemma 4.3 as printed is false** (`lemma:boundary-continuity`): for `φ = ℓ¹`, `U = (-1, 1)²`, `f ≡ 1` and `x₀ = (0, 1)`, no constant `A_{φ,U,x₀}`
makes `sup_{B(x₀,δ)} u_n ≤ A (sup_U f)^{1/2} √(δ n)` hold almost surely for all large `n` uniformly in
`δ ∈ (0, 1)`. With `c = 1/(A² + 1)`, `δ = c/n` and `x = (0, 1 - δ)`, the event `E_n` that `X_n` meets the four
rectangles of `QuadEvent` forces `u_n(x) ≥ 1 > A √c`; its probability stays above `(1 - e^{-c/16})² - 2e^{-n/16}`
(`lower_bound`), while the printed statement would give `P(E_n) → 0` by dominated convergence. The printed proof
 only bounds the `limsup` in `n` for each fixed `δ`, which is
`Lemma43BoundaryContinuityCorrectedStmt`. -/
theorem not_lemma43BoundaryContinuityStmt : ¬ Lemma43BoundaryContinuityStmt.{u} := by
  intro H
  have hPE : IsParetoEfficient ellOne openSquare :=
    lemma41 thm21 _ _ isOpen_openSquare isBounded_openSquare convex_openSquare
  have hC : IsCompatible ellOne openSquare :=
    prop45 thm21 _ _ isPolyhedral_ellOne isBounded_openSquare isOpen_openSquare hPE
  obtain ⟨A, hApos, hA⟩ := H ellOne openSquare isBounded_openSquare isOpen_openSquare hPE hC
  obtain ⟨Ω, mΩ, P, hP, X, hX⟩ := thm11PoissonRealizationStep.{u} openSquare (fun _ => 1) isOpen_openSquare
    isBounded_openSquare isAdmissibleDensity_one
  have hae := hA (fun _ => 1) isAdmissibleDensity_one Ω P X hX
  have ha : 0 < A (pt 0 1) := hApos _ pt_zero_one_mem_frontier
  obtain ⟨c, hc_def⟩ : ∃ c : ℝ, c = 1 / (A (pt 0 1) ^ 2 + 1) := ⟨_, rfl⟩
  have hc0 : 0 < c := by rw [hc_def]; positivity
  have hc1 : c ≤ 1 := by
    rw [hc_def, div_le_one (by positivity)]
    nlinarith [sq_nonneg (A (pt 0 1))]
  have hac : A (pt 0 1) * Real.sqrt c < 1 := by rw [hc_def]; exact mul_sqrt_lt_one ha
  have hnδ : ∀ n : ℕ, 2 ≤ n → 0 < (n : ℝ) ∧ 0 < c / n ∧ c / n < 1 := by
    intro n hn
    have h2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have hnpos : (0 : ℝ) < n := by linarith
    refine ⟨hnpos, div_pos hc0 hnpos, ?_⟩
    rw [div_lt_one hnpos]
    linarith
  have hEm : ∀ n : ℕ, MeasurableSet {ω | QuadEvent (X n ω) (c / n)} := fun n =>
    measurableSet_quadEvent (hX n) _
  have hlim : ∀ᵐ ω ∂P, ∀ᶠ n in atTop, ω ∈ {ω | QuadEvent (X n ω) (c / n)} ↔ ω ∈ (∅ : Set Ω) := by
    have hfin : ∀ᵐ ω ∂P, ∀ n, (X n ω).Finite := ae_all_iff.2 fun n => by
      filter_upwards [(hX n).ae_finite_inter MeasurableSet.univ
        (isAdmissibleDensity_one.poissonIntensity_lt_top isBounded_openSquare n _)] with ω hω
      rwa [inter_univ] at hω
    filter_upwards [hae, hfin] with ω hω hωfin
    filter_upwards [hω.1 _ pt_zero_one_mem_frontier, eventually_ge_atTop 2] with n hn hn2
    simp only [mem_empty_iff_false, iff_false]
    intro hE
    obtain ⟨hnpos, hδ0, hδ1⟩ := hnδ n hn2
    have hx : pt 0 (1 - c / n) ∈ Metric.closedBall (pt 0 1) (c / n) := by
      rw [Metric.mem_closedBall, dist_pt_zero_pt_zero, show 1 - c / n - 1 = -(c / n) by ring, abs_neg,
        abs_of_pos hδ0]
    have hbound := hn (c / n) ⟨hδ0, hδ1⟩ _ hx
    have hone := one_le_heightReal_of_quadEvent (hωfin n) hδ0 hδ1 hE
    have hcn : c / n * n = c := by field_simp
    rw [sSup_image_one, Real.sqrt_one, mul_one, hcn] at hbound
    linarith
  have htend := tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure atTop MeasurableSet.empty
    (As := fun n : ℕ => {ω | QuadEvent (X n ω) (c / n)}) hEm hlim
  rw [measure_empty] at htend
  have hr0 : Tendsto (fun n : ℕ => Real.exp (-((n : ℝ) * (1 / 16)))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_natCast_atTop_atTop.atTop_mul_const (by norm_num : (0 : ℝ) < 1 / 16))
  have hr : Tendsto (fun n : ℕ => ENNReal.ofReal (Real.exp (-((n : ℝ) * (1 / 16))))) atTop (𝓝 0) := by
    have := ENNReal.tendsto_ofReal hr0
    rwa [ENNReal.ofReal_zero] at this
  have hsum := (htend.add hr).add hr
  rw [add_zero, add_zero] at hsum
  have hlow : ∀ᶠ n : ℕ in atTop,
      (1 - ENNReal.ofReal (Real.exp (-(c / 16)))) * (1 - ENNReal.ofReal (Real.exp (-(c / 16)))) ≤
        P {ω | QuadEvent (X n ω) (c / n)} + ENNReal.ofReal (Real.exp (-((n : ℝ) * (1 / 16)))) +
          ENNReal.ofReal (Real.exp (-((n : ℝ) * (1 / 16)))) := by
    filter_upwards [eventually_ge_atTop 2] with n hn2
    obtain ⟨hnpos, hδ0, hδ1⟩ := hnδ n hn2
    have hb := lower_bound (hX n) hδ0 hδ1
    have hmean : (n : ℝ) * (c / n / 16) = c / 16 := by field_simp
    rwa [hmean] at hb
  have hq := ge_of_tendsto hsum hlow
  have he : ENNReal.ofReal (Real.exp (-(c / 16))) < 1 := by
    rw [ENNReal.ofReal_lt_one]
    exact Real.exp_lt_one_iff.2 (by linarith)
  have hpos : (1 - ENNReal.ofReal (Real.exp (-(c / 16)))) ≠ 0 := (tsub_pos_of_lt he).ne'
  exact absurd hq (not_le.2 (ENNReal.mul_pos hpos hpos))

end ParetoPeeling
