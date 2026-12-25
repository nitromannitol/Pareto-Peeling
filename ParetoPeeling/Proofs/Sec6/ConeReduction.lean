import ParetoPeeling.Steps.Sec6.Lemma62
import ParetoPeeling.Steps.Sec6.Lemma63
import ParetoPeeling.Steps.Sec2.Prop21
import ParetoPeeling.Steps.Sec2.Cor21

/-! # Lemmas 6.2 and 6.3: forcing a peeling direction

Proofs of the steps of `ParetoPeeling.Steps.Sec6.Lemma62` and `ParetoPeeling.Steps.Sec6.Lemma63`, and

* `lemma62 : Thm21DurierStmt → Lemma62ConeReductionStmt` — Lemma 6.2 (`lemma:cone-reduction`);
* `lemma63Corrected : Thm21DurierStmt → Lemma63ForcePeelCorrectedStmt` — Lemma 6.3 corrected
  (`lemma:force-peel`).

Theorem 2.1 (Durier, cited) is the only literature input, taken as an explicit hypothesis.

**The four cones.** Fix `p ∈ 𝒩*` with basis `(w, v) = (w_p, v_p)`, `K = w × v > 0`. In cross-product
coordinates `int(Q_p) = {v × z < 0 < w × z}` and `int(𝒬_p) = {v × z > 0, w × z > 0}`. Given points
`z_1 ∈ int(Q_p)`, `z_2 ∈ -int(Q_p)`, `z_3 ∈ int(𝒬_p)`, `z_4 ∈ -int(𝒬_p)`:

* (`mem_interior_flatCone_of_four`) for every `p' ∈ 𝒩*` some `z_j` lies in `int(Q_{p'})`: `z_1` if `p' = p`,
  `z_2` if `p' = -p` (eq. `eq:negation-thing`), and otherwise `int(𝒬_p) ⊆ int(Q_{p'})` or
  `-int(𝒬_p) ⊆ int(Q_{p'})` (the paper's two cases are swapped). With `(w', v') = (w_{p'}, v_{p'})`
  and `a = v' × v`, `b = w' × v`, `c = v' × w`, `d = w' × w`: since `int(𝒬_p)` is disjoint from
  `int(𝒬_{p'})` and `int(𝒬_{-p'}) = -int(𝒬_{p'})` (and symmetrically), testing the points `s v - t w` and
  `s v' - t w'` (`s, t > 0`) and letting `s` or `t` tend to `0` gives `ab, cd, ac, bd ≤ 0` and
  `(a - c)(b - d) ≤ 0`, while `ad - bc = (w × v)(w' × v') > 0`. These force `a ≤ 0 ≤ b, c` and `d ≤ 0`
  (`𝒬_p ⊆ Q_{p'}`) or the reverse signs (`-𝒬_p ⊆ Q_{p'}`).
* (`pos_inner_of_four`) for every `n ≠ 0` some `z_j` lies in the open half-plane `{⟨n, ·⟩ > 0}`: with
  `α = ⟨n, w⟩`, `β = ⟨n, v⟩`, `K ⟨n, z⟩ = (w × z) β - (v × z) α`, and `⟨n, z_j⟩ ≤ 0` for all `j` forces
  `α = β = 0`, i.e. `n = 0`.

**Lemma 6.2.** `Lemma62FlattenedConeStep` is proved from the definition `eq:flattened-hull`: the flattened norm is
`φ_{Q_p}(α w + β v) = |α| + |β|` (`flattenedNorm_smul_add_smul`, the gauge of the parallelogram
`conv(v, w, -w, -v) = {|z × v| + |w × z| ≤ w × v}`), and if no point of `A` lies in `x + int(K)` for one of the four
cones `K = cone(e_1, e_2)`, then `x + (t/2)(e_1 + e_2)` is at least as close as `x + t(e_1 + e_2)` to every point
of `A`. `Lemma62ConeConditionStep` is Theorem 2.1 for `φ` and the four-cone lemmas.

**Lemma 6.3.** `Lemma63FourConeDPPStep` is the dynamic programming principle (Proposition 2.1, from Theorem 2.1)
and the four-cone lemmas; `Lemma63LowerSemicontinuityStep` holds because the superlevel sets `{u_A ≥ k}` are the
open sets `int(E_k(A))`.
-/

open Set Filter Topology
open scoped InnerProductSpace Pointwise

namespace ParetoPeeling

namespace ConeReduction

variable {φ : PlanarNorm} {p : Plane}

/-! ### Coordinates -/

lemma interior_neg_set (s : Set Plane) : interior (-s) = -interior s :=
  ((Homeomorph.neg Plane).preimage_interior s).symm

/-- Cramer's rule for cross products: `(w × v)(y × z) = (w × z)(y × v) - (v × z)(y × w)`. -/
lemma cross_mul_cross_eq (w v z y : Plane) :
    cross w v * cross y z = cross w z * cross y v - cross v z * cross y w := by
  simp only [cross]; ring

/-- Cramer's rule for inner products: `(w × v)⟨n, z⟩ = (w × z)⟨n, v⟩ - (v × z)⟨n, w⟩`. -/
lemma cross_mul_inner_eq (w v z n : Plane) :
    cross w v * ⟪n, z⟫_ℝ = cross w z * ⟪n, v⟫_ℝ - cross v z * ⟪n, w⟫_ℝ := by
  simp only [cross, inner_eq_coord]; ring

lemma cross_flatW_flatV_pos (hp : p ∈ φ.cornerSet) : 0 < cross (φ.flatW p) (φ.flatV p) :=
  (φ.isFlatConeBasis_flatW_flatV hp).2.2.1

/-! ### The open cones `int(Q_p)` and `int(𝒬_p)` in cross-product coordinates -/

lemma cross_of_mem_interior_flatCone (hp : p ∈ φ.cornerSet) {z : Plane}
    (hz : z ∈ interior (φ.flatCone p)) : cross (φ.flatV p) z < 0 ∧ 0 < cross (φ.flatW p) z := by
  have hK := cross_flatW_flatV_pos hp
  set w := φ.flatW p
  set v := φ.flatV p
  obtain ⟨t, ht, h1⟩ := exists_pos_add_smul_mem_of_mem_interior hz (-w)
  obtain ⟨t', ht', h2⟩ := exists_pos_add_smul_mem_of_mem_interior hz (-v)
  rw [φ.flatCone_eq_setOf_cross hp] at h1 h2
  have e1 : cross v (z + t • -w) = cross v z + t * cross w v := by
    simp only [cross, PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul]; ring
  have e2 : cross w (z + t' • -v) = cross w z - t' * cross w v := by
    simp only [cross, PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul]; ring
  have h1' : cross v (z + t • -w) ≤ 0 := h1.1
  have h2' : 0 ≤ cross w (z + t' • -v) := h2.2
  rw [e1] at h1'
  rw [e2] at h2'
  exact ⟨by nlinarith, by nlinarith⟩

lemma mem_interior_flatCone_of_cross (hp : p ∈ φ.cornerSet) {z : Plane} (h1 : cross (φ.flatV p) z < 0)
    (h2 : 0 < cross (φ.flatW p) z) : z ∈ interior (φ.flatCone p) := by
  refine interior_maximal (fun y hy => ?_) ((isOpen_lt (continuous_cross_right _) continuous_const).inter
    (isOpen_lt continuous_const (continuous_cross_right _))) ⟨h1, h2⟩
  rw [φ.flatCone_eq_setOf_cross hp]
  exact ⟨hy.1.le, hy.2.le⟩

lemma cross_of_mem_interior_facetCone (hp : p ∈ φ.cornerSet) {z : Plane}
    (hz : z ∈ interior (φ.facetCone p)) : 0 < cross (φ.flatV p) z ∧ 0 < cross (φ.flatW p) z := by
  have hK := cross_flatW_flatV_pos hp
  set w := φ.flatW p
  set v := φ.flatV p
  obtain ⟨t, ht, h1⟩ := exists_pos_add_smul_mem_of_mem_interior hz w
  obtain ⟨t', ht', h2⟩ := exists_pos_add_smul_mem_of_mem_interior hz (-v)
  rw [φ.facetCone_eq_setOf_cross hp] at h1 h2
  have e1 : cross v (z + t • w) = cross v z - t * cross w v := by
    simp only [cross, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have e2 : cross w (z + t' • -v) = cross w z - t' * cross w v := by
    simp only [cross, PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul]; ring
  have h1' : 0 ≤ cross v (z + t • w) := h1.1
  have h2' : 0 ≤ cross w (z + t' • -v) := h2.2
  rw [e1] at h1'
  rw [e2] at h2'
  exact ⟨by nlinarith, by nlinarith⟩

lemma mem_interior_facetCone_of_cross (hp : p ∈ φ.cornerSet) {z : Plane} (h1 : 0 < cross (φ.flatV p) z)
    (h2 : 0 < cross (φ.flatW p) z) : z ∈ interior (φ.facetCone p) := by
  refine interior_maximal (fun y hy => ?_) ((isOpen_lt continuous_const (continuous_cross_right _)).inter
    (isOpen_lt continuous_const (continuous_cross_right _))) ⟨h1, h2⟩
  rw [φ.facetCone_eq_setOf_cross hp]
  exact ⟨hy.1.le, hy.2.le⟩

/-! ### Two facet cones -/

/-- For `p ≠ ±p'` in `𝒩*`, a point of `int(𝒬_p)` lies in neither `int(𝒬_{p'})` nor `-int(𝒬_{p'})`, so
`(v_{p'} × z)(w_{p'} × z) ≤ 0`. -/
lemma cross_mul_cross_nonpos {p' : Plane} (hp' : p' ∈ φ.cornerSet) (h1 : p ≠ p')
    (h2 : p ≠ -p') {z : Plane} (hz : z ∈ interior (φ.facetCone p)) :
    cross (φ.flatV p') z * cross (φ.flatW p') z ≤ 0 := by
  by_contra hcon
  push Not at hcon
  rcases pos_and_pos_or_neg_and_neg_of_mul_pos hcon with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · exact Set.disjoint_left.1 (φ.disjoint_interior_facetCone h1) hz
      (mem_interior_facetCone_of_cross hp' ha hb)
  · have hneg : -z ∈ interior (φ.facetCone p') :=
      mem_interior_facetCone_of_cross hp' (by rw [cross_neg_right]; linarith)
        (by rw [cross_neg_right]; linarith)
    have hz' : z ∈ interior (φ.facetCone (-p')) := by
      rw [PlanarNorm.facetCone_neg, interior_neg_set, Set.mem_neg]
      exact hneg
    exact Set.disjoint_left.1 (φ.disjoint_interior_facetCone h2) hz hz'

/-- If `(a - t c)(b - t d) ≤ 0` for all `t > 0`, then `ab ≤ 0` (let `t → 0`). -/
lemma mul_nonpos_of_forall_pos {a b c d : ℝ} (h : ∀ t : ℝ, 0 < t → (a - t * c) * (b - t * d) ≤ 0) :
    a * b ≤ 0 := by
  have hc : Tendsto (fun t : ℝ => (a - t * c) * (b - t * d)) (𝓝[>] 0) (𝓝 (a * b)) := by
    have : Continuous fun t : ℝ => (a - t * c) * (b - t * d) := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  exact le_of_tendsto hc (eventually_nhdsWithin_of_forall h)

/-- The sign pattern of the cross products of two flat-cone bases. -/
lemma signs_of_cross_products {a b c d : ℝ} (hab : a * b ≤ 0) (hcd : c * d ≤ 0) (hac : a * c ≤ 0)
    (hbd : b * d ≤ 0) (h11 : (a - c) * (b - d) ≤ 0) (hP : 0 < a * d - b * c) :
    (a ≤ 0 ∧ 0 ≤ b ∧ 0 ≤ c ∧ d ≤ 0) ∨ (0 ≤ a ∧ b ≤ 0 ∧ c ≤ 0 ∧ 0 ≤ d) := by
  rcases lt_trichotomy a 0 with ha | ha | ha
  · have hb : 0 ≤ b := by by_contra h; push Not at h; nlinarith
    have hc : 0 ≤ c := by by_contra h; push Not at h; nlinarith
    refine Or.inl ⟨ha.le, hb, hc, ?_⟩
    by_contra hd
    push Not at hd
    have hb0 : b ≤ 0 := by by_contra h; push Not at h; nlinarith
    have hc0 : c ≤ 0 := by by_contra h; push Not at h; nlinarith
    have hb' : b = 0 := le_antisymm hb0 hb
    have hc' : c = 0 := le_antisymm hc0 hc
    subst hb' hc'
    nlinarith
  · subst ha
    exfalso
    have hbc : b * c < 0 := by linarith
    rcases lt_trichotomy d 0 with hd | hd | hd
    · have hb : 0 ≤ b := by by_contra h; push Not at h; nlinarith
      have hc : 0 ≤ c := by by_contra h; push Not at h; nlinarith
      nlinarith [mul_nonneg hb hc]
    · subst hd
      nlinarith
    · have hb : b ≤ 0 := by by_contra h; push Not at h; nlinarith
      have hc : c ≤ 0 := by by_contra h; push Not at h; nlinarith
      nlinarith [mul_nonneg_of_nonpos_of_nonpos hb hc]
  · have hb : b ≤ 0 := by by_contra h; push Not at h; nlinarith
    have hc : c ≤ 0 := by by_contra h; push Not at h; nlinarith
    refine Or.inr ⟨ha.le, hb, hc, ?_⟩
    by_contra hd
    push Not at hd
    have hb0 : 0 ≤ b := by by_contra h; push Not at h; nlinarith
    have hc0 : 0 ≤ c := by by_contra h; push Not at h; nlinarith
    have hb' : b = 0 := le_antisymm hb hb0
    have hc' : c = 0 := le_antisymm hc hc0
    subst hb' hc'
    nlinarith

/-! ### The four-cone lemmas -/

/-- **Four cones and the flat cones** (proof of Lemma 6.2(i)): for
`p, p' ∈ 𝒩*` and `z_1 ∈ int(Q_p)`, `z_2 ∈ -int(Q_p)`, `z_3 ∈ int(𝒬_p)`, `z_4 ∈ -int(𝒬_p)`, some `z_j` lies in
`int(Q_{p'})`. -/
theorem mem_interior_flatCone_of_four (hp : p ∈ φ.cornerSet) {p' : Plane} (hp' : p' ∈ φ.cornerSet)
    {z₁ z₂ z₃ z₄ : Plane} (h₁ : z₁ ∈ interior (φ.flatCone p)) (h₂ : -z₂ ∈ interior (φ.flatCone p))
    (h₃ : z₃ ∈ interior (φ.facetCone p)) (h₄ : -z₄ ∈ interior (φ.facetCone p)) :
    z₁ ∈ interior (φ.flatCone p') ∨ z₂ ∈ interior (φ.flatCone p') ∨
      z₃ ∈ interior (φ.flatCone p') ∨ z₄ ∈ interior (φ.flatCone p') := by
  by_cases e1 : p' = p
  · subst e1
    exact Or.inl h₁
  by_cases e2 : p' = -p
  · subst e2
    refine Or.inr (Or.inl ?_)
    rw [PlanarNorm.flatCone_neg, interior_neg_set, Set.mem_neg]
    exact h₂
  have n1 : p ≠ p' := Ne.symm e1
  have n2 : p ≠ -p' := by
    intro h
    apply e2
    rw [h, neg_neg]
  have n2' : p' ≠ -p := e2
  have hK := cross_flatW_flatV_pos hp
  have hK' := cross_flatW_flatV_pos hp'
  set w := φ.flatW p with hw
  set v := φ.flatV p with hv
  set w' := φ.flatW p' with hw'
  set v' := φ.flatV p' with hv'
  -- test points of the open facet cones
  have T1 : ∀ s t : ℝ, 0 < s → 0 < t → s • v - t • w ∈ interior (φ.facetCone p) := by
    intro s t hs ht
    refine mem_interior_facetCone_of_cross hp ?_ ?_
    · have e : cross v (s • v - t • w) = t * cross w v := by
        simp only [cross, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
      rw [e]; positivity
    · have e : cross w (s • v - t • w) = s * cross w v := by
        simp only [cross, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
      rw [e]; positivity
  have T2 : ∀ s t : ℝ, 0 < s → 0 < t → s • v' - t • w' ∈ interior (φ.facetCone p') := by
    intro s t hs ht
    refine mem_interior_facetCone_of_cross hp' ?_ ?_
    · have e : cross v' (s • v' - t • w') = t * cross w' v' := by
        simp only [cross, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
      rw [e]; positivity
    · have e : cross w' (s • v' - t • w') = s * cross w' v' := by
        simp only [cross, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
      rw [e]; positivity
  have q1 := fun s t hs ht => cross_mul_cross_nonpos hp' n1 n2 (T1 s t hs ht)
  have q2 := fun s t hs ht => cross_mul_cross_nonpos hp e1 n2' (T2 s t hs ht)
  -- the cross products `a = v' × v`, `b = w' × v`, `c = v' × w`, `d = w' × w`
  have hab : cross v' v * cross w' v ≤ 0 :=
    mul_nonpos_of_forall_pos (c := cross v' w) (d := cross w' w) fun t ht => by
      convert q1 1 t one_pos ht using 1
      simp only [cross, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have hcd : cross v' w * cross w' w ≤ 0 :=
    mul_nonpos_of_forall_pos (c := cross v' v) (d := cross w' v) fun t ht => by
      convert q1 t 1 ht one_pos using 1
      simp only [cross, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have hac : cross v' v * cross v' w ≤ 0 :=
    mul_nonpos_of_forall_pos (c := cross w' v) (d := cross w' w) fun t ht => by
      convert q2 1 t one_pos ht using 1
      simp only [cross, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have hbd : cross w' v * cross w' w ≤ 0 :=
    mul_nonpos_of_forall_pos (c := cross v' v) (d := cross v' w) fun t ht => by
      convert q2 t 1 ht one_pos using 1
      simp only [cross, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have h11 : (cross v' v - cross v' w) * (cross w' v - cross w' w) ≤ 0 := by
    convert q1 1 1 one_pos one_pos using 1
    simp only [cross, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have hP : 0 < cross v' v * cross w' w - cross w' v * cross v' w := by
    have e : cross v' v * cross w' w - cross w' v * cross v' w = cross w v * cross w' v' := by
      simp only [cross]; ring
    rw [e]; positivity
  rcases signs_of_cross_products hab hcd hac hbd h11 hP with ⟨ha, hb, hc, hd⟩ | ⟨ha, hb, hc, hd⟩
  · -- `𝒬_p ⊆ Q_{p'}`
    refine Or.inr (Or.inr (Or.inl ?_))
    have hsub : interior (φ.facetCone p) ⊆ φ.flatCone p' := by
      intro z hz
      have hz' := interior_subset hz
      rw [φ.facetCone_eq_setOf_cross hp] at hz'
      obtain ⟨hz1, hz2⟩ := hz'
      rw [φ.flatCone_eq_setOf_cross hp']
      have i1 := cross_mul_cross_eq w v z v'
      have i2 := cross_mul_cross_eq w v z w'
      constructor
      · nlinarith [mul_nonpos_of_nonneg_of_nonpos hz2 ha, mul_nonneg hz1 hc]
      · nlinarith [mul_nonneg hz2 hb, mul_nonpos_of_nonneg_of_nonpos hz1 hd]
    exact interior_maximal hsub isOpen_interior h₃
  · -- `-𝒬_p ⊆ Q_{p'}`
    refine Or.inr (Or.inr (Or.inr ?_))
    have hsub : -interior (φ.facetCone p) ⊆ φ.flatCone p' := by
      intro z hz
      have hz' := interior_subset (Set.mem_neg.1 hz)
      rw [φ.facetCone_eq_setOf_cross hp] at hz'
      obtain ⟨hz1, hz2⟩ := hz'
      rw [φ.flatCone_eq_setOf_cross hp']
      have i1 := cross_mul_cross_eq w v (-z) v'
      have i2 := cross_mul_cross_eq w v (-z) w'
      rw [cross_neg_right] at i1 i2
      constructor
      · nlinarith [mul_nonneg hz2 ha, mul_nonpos_of_nonneg_of_nonpos hz1 hc]
      · nlinarith [mul_nonpos_of_nonneg_of_nonpos hz2 hb, mul_nonneg hz1 hd]
    exact interior_maximal hsub isOpen_interior.neg (Set.mem_neg.2 h₄)

/-- **Four cones and the half-planes**: for `p ∈ 𝒩*`, `n ≠ 0` and `z_1 ∈ int(Q_p)`, `z_2 ∈ -int(Q_p)`,
`z_3 ∈ int(𝒬_p)`, `z_4 ∈ -int(𝒬_p)`, some `z_j` satisfies `⟨n, z_j⟩ > 0`. -/
theorem pos_inner_of_four (hp : p ∈ φ.cornerSet) {n : Plane} (hn : n ≠ 0)
    {z₁ z₂ z₃ z₄ : Plane} (h₁ : z₁ ∈ interior (φ.flatCone p)) (h₂ : -z₂ ∈ interior (φ.flatCone p))
    (h₃ : z₃ ∈ interior (φ.facetCone p)) (h₄ : -z₄ ∈ interior (φ.facetCone p)) :
    0 < ⟪n, z₁⟫_ℝ ∨ 0 < ⟪n, z₂⟫_ℝ ∨ 0 < ⟪n, z₃⟫_ℝ ∨ 0 < ⟪n, z₄⟫_ℝ := by
  have hK := cross_flatW_flatV_pos hp
  obtain ⟨a1, b1⟩ := cross_of_mem_interior_flatCone hp h₁
  obtain ⟨a2, b2⟩ := cross_of_mem_interior_flatCone hp h₂
  obtain ⟨a3, b3⟩ := cross_of_mem_interior_facetCone hp h₃
  obtain ⟨a4, b4⟩ := cross_of_mem_interior_facetCone hp h₄
  rw [cross_neg_right] at a2 b2 a4 b4
  set w := φ.flatW p
  set v := φ.flatV p
  have i1 := cross_mul_inner_eq w v z₁ n
  have i2 := cross_mul_inner_eq w v z₂ n
  have i3 := cross_mul_inner_eq w v z₃ n
  have i4 := cross_mul_inner_eq w v z₄ n
  by_contra hcon
  push Not at hcon
  obtain ⟨c1, c2, c3, c4⟩ := hcon
  have E1 : cross w z₁ * ⟪n, v⟫_ℝ - cross v z₁ * ⟪n, w⟫_ℝ ≤ 0 := by
    rw [← i1]; exact mul_nonpos_of_nonneg_of_nonpos hK.le c1
  have E2 : cross w z₂ * ⟪n, v⟫_ℝ - cross v z₂ * ⟪n, w⟫_ℝ ≤ 0 := by
    rw [← i2]; exact mul_nonpos_of_nonneg_of_nonpos hK.le c2
  have E3 : cross w z₃ * ⟪n, v⟫_ℝ - cross v z₃ * ⟪n, w⟫_ℝ ≤ 0 := by
    rw [← i3]; exact mul_nonpos_of_nonneg_of_nonpos hK.le c3
  have E4 : cross w z₄ * ⟪n, v⟫_ℝ - cross v z₄ * ⟪n, w⟫_ℝ ≤ 0 := by
    rw [← i4]; exact mul_nonpos_of_nonneg_of_nonpos hK.le c4
  set α := ⟪n, w⟫_ℝ with hα
  set β := ⟪n, v⟫_ℝ with hβ
  have hα0 : α = 0 := by
    rcases lt_trichotomy α 0 with h | h | h
    · exfalso
      rcases le_or_gt β 0 with hb | hb
      · nlinarith [mul_nonneg_of_nonpos_of_nonpos (by linarith : cross w z₂ ≤ 0) hb,
          mul_neg_of_pos_of_neg (by linarith : 0 < cross v z₂) h]
      · nlinarith [mul_pos b3 hb, mul_neg_of_pos_of_neg a3 h]
    · exact h
    · exfalso
      rcases le_or_gt β 0 with hb | hb
      · nlinarith [mul_nonneg_of_nonpos_of_nonpos (by linarith : cross w z₄ ≤ 0) hb,
          mul_neg_of_neg_of_pos (by linarith : cross v z₄ < 0) h]
      · nlinarith [mul_pos b1 hb, mul_neg_of_neg_of_pos a1 h]
  have hβ0 : β = 0 := by
    rw [hα0, mul_zero, sub_zero] at E1 E2
    rcases lt_trichotomy β 0 with h | h | h
    · nlinarith [mul_pos_of_neg_of_neg (by linarith : cross w z₂ < 0) h]
    · exact h
    · nlinarith [mul_pos b1 h]
  apply hn
  rw [hα, inner_eq_coord] at hα0
  rw [hβ, inner_eq_coord] at hβ0
  have hK' : cross w v ≠ 0 := hK.ne'
  unfold cross at hK'
  rw [plane_ext_iff]
  constructor
  · have : n 0 * (w 0 * v 1 - w 1 * v 0) = 0 := by linear_combination (v 1) * hα0 - (w 1) * hβ0
    simpa [hK'] using this
  · have : n 1 * (w 0 * v 1 - w 1 * v 0) = 0 := by linear_combination (w 0) * hβ0 - (v 0) * hα0
    simpa [hK'] using this

/-! ### Helpers for the cone condition -/

lemma perp_ne_zero {q : Plane} (hq : q ≠ 0) : perp q ≠ 0 := by
  intro h
  apply hq
  have h0 := congrArg (fun z : Plane => z 0) h
  have h1 := congrArg (fun z : Plane => z 1) h
  simp only [perp, pt_zero, pt_one, PiLp.zero_apply] at h0 h1
  rw [plane_ext_iff]
  exact ⟨by simpa using h1, by simpa using h0⟩

/-- The four points of eq. `eq:polyhedral_cone_condition`, as displacements from `x`. -/
lemma four_of_mem {x y₁p y₁m y₂p y₂m : Plane} (h1 : y₁p ∈ x +ᵥ interior (φ.flatCone p))
    (h2 : y₁m ∈ x +ᵥ -interior (φ.flatCone p)) (h3 : y₂p ∈ x +ᵥ interior (φ.facetCone p))
    (h4 : y₂m ∈ x +ᵥ -interior (φ.facetCone p)) :
    y₁p - x ∈ interior (φ.flatCone p) ∧ -(y₁m - x) ∈ interior (φ.flatCone p) ∧
      y₂p - x ∈ interior (φ.facetCone p) ∧ -(y₂m - x) ∈ interior (φ.facetCone p) :=
  ⟨mem_vadd_set_iff_sub_mem.1 h1, Set.mem_neg.1 (mem_vadd_set_iff_sub_mem.1 h2),
    mem_vadd_set_iff_sub_mem.1 h3, Set.mem_neg.1 (mem_vadd_set_iff_sub_mem.1 h4)⟩

/-! ### The flattened norm `φ_{Q_p}` -/

/-- The parallelogram `conv(v_p, w_p, -w_p, -v_p)` in cross-product coordinates:
`{z | |z × v_p| + |w_p × z| ≤ w_p × v_p}`, i.e. `{a w_p + b v_p | |a| + |b| ≤ 1}`. -/
lemma flattenedBall_eq (hp : p ∈ φ.cornerSet) :
    φ.flattenedBall p =
      {z | |cross z (φ.flatV p)| + |cross (φ.flatW p) z| ≤ cross (φ.flatW p) (φ.flatV p)} := by
  have hK := cross_flatW_flatV_pos hp
  unfold PlanarNorm.flattenedBall
  set w := φ.flatW p
  set v := φ.flatV p
  have hconv : Convex ℝ {z : Plane | |cross z v| + |cross w z| ≤ cross w v} := by
    intro z₁ h₁ z₂ h₂ a b ha hb hab
    simp only [Set.mem_setOf_eq] at h₁ h₂ ⊢
    have e1 : cross (a • z₁ + b • z₂) v = a * cross z₁ v + b * cross z₂ v := by
      simp only [cross, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    have e2 : cross w (a • z₁ + b • z₂) = a * cross w z₁ + b * cross w z₂ := by
      simp only [cross, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    rw [e1, e2]
    have f1 := abs_add_le (a * cross z₁ v) (b * cross z₂ v)
    have f2 := abs_add_le (a * cross w z₁) (b * cross w z₂)
    rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb] at f1 f2
    nlinarith [mul_le_mul_of_nonneg_left h₁ ha, mul_le_mul_of_nonneg_left h₂ hb]
  apply Set.Subset.antisymm
  · refine convexHull_min ?_ hconv
    have cvv : cross v v = 0 := by simp only [cross]; ring
    have cww : cross w w = 0 := by simp only [cross]; ring
    intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl | rfl | rfl <;>
      simp only [Set.mem_setOf_eq, cross_neg_left, cross_neg_right, cvv, cww, abs_neg, abs_zero,
        abs_of_pos hK, neg_zero, zero_add, add_zero, le_refl]
  · intro z hz
    simp only [Set.mem_setOf_eq] at hz
    set α := cross z v / cross w v
    set β := cross w z / cross w v
    have hz_eq : z = α • w + β • v := eq_cross_div_smul_add hK.ne' z
    have hαβ : |α| + |β| ≤ 1 := by
      rw [abs_div, abs_div, abs_of_pos hK, ← add_div, div_le_one hK]
      exact hz
    set r := 1 - |α| - |β| with hr_def
    have hr : 0 ≤ r := by linarith
    have hmem : ∀ i, ![w, -w, v, -v] i ∈ convexHull ℝ ({v, w, -w, -v} : Set Plane) := by
      intro i
      apply subset_convexHull
      fin_cases i <;> simp
    have hsum := (convex_convexHull ℝ ({v, w, -w, -v} : Set Plane)).sum_mem (t := Finset.univ)
      (w := ![(|α| + α) / 2 + r / 2, (|α| - α) / 2 + r / 2, (|β| + β) / 2, (|β| - β) / 2])
      (z := ![w, -w, v, -v]) ?_ ?_ (fun i _ => hmem i)
    · convert hsum using 1
      rw [Fin.sum_univ_four]
      conv_lhs => rw [hz_eq]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.head_cons, Matrix.tail_cons]
      module
    · intro i _
      fin_cases i <;> simp <;> linarith [le_abs_self α, neg_abs_le α, le_abs_self β, neg_abs_le β]
    · rw [Fin.sum_univ_four]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.head_cons, Matrix.tail_cons]
      rw [hr_def]
      ring

/-- The flattened norm in cross-product coordinates: `φ_{Q_p}(z) = (|z × v_p| + |w_p × z|) / (w_p × v_p)`
(the gauge of the parallelogram `PlanarNorm.flattenedBall`). -/
lemma flattenedNorm_eq (hp : p ∈ φ.cornerSet) (z : Plane) :
    φ.flattenedNorm p z =
      (|cross z (φ.flatV p)| + |cross (φ.flatW p) z|) / cross (φ.flatW p) (φ.flatV p) := by
  have hK := cross_flatW_flatV_pos hp
  unfold PlanarNorm.flattenedNorm
  rw [gauge_def', flattenedBall_eq hp]
  set w := φ.flatW p
  set v := φ.flatV p
  have hN : 0 ≤ |cross z v| + |cross w z| := by positivity
  have hset : {r ∈ Set.Ioi (0 : ℝ) | r⁻¹ • z ∈ {z : Plane | |cross z v| + |cross w z| ≤ cross w v}} =
      Set.Ioi 0 ∩ Set.Ici ((|cross z v| + |cross w z|) / cross w v) := by
    ext r
    simp only [Set.mem_setOf_eq, Set.mem_Ioi, Set.mem_inter_iff, Set.mem_Ici]
    refine and_congr_right fun hr => ?_
    rw [cross_smul_left, cross_smul_right, abs_mul, abs_mul, abs_inv, abs_of_pos hr, ← mul_add,
      inv_mul_le_iff₀ hr, div_le_iff₀ hK]
  rw [hset]
  rcases (div_nonneg hN hK.le).eq_or_lt with h0 | hpos
  · rw [← h0, Set.inter_eq_left.2 Set.Ioi_subset_Ici_self, csInf_Ioi]
  · rw [Set.inter_eq_right.2 (Set.Ici_subset_Ioi.2 hpos), csInf_Ici]

/-- The flattened norm is the `ℓ¹` norm in the basis `(w_p, v_p)`: `φ_{Q_p}(a w_p + b v_p) = |a| + |b|`. -/
lemma flattenedNorm_smul_add_smul (hp : p ∈ φ.cornerSet) (a b : ℝ) :
    φ.flattenedNorm p (a • φ.flatW p + b • φ.flatV p) = |a| + |b| := by
  have hK := cross_flatW_flatV_pos hp
  rw [flattenedNorm_eq hp]
  have e1 : cross (a • φ.flatW p + b • φ.flatV p) (φ.flatV p) = a * cross (φ.flatW p) (φ.flatV p) := by
    simp only [cross, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have e2 : cross (φ.flatW p) (a • φ.flatW p + b • φ.flatV p) = b * cross (φ.flatW p) (φ.flatV p) := by
    simp only [cross, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  rw [e1, e2, abs_mul, abs_mul, abs_of_pos hK, ← add_mul, mul_div_cancel_right₀ _ hK.ne']

/-- **The flattened hull sees every quadrant** (the "only if" direction of Theorem 2.1 for the parallelogram
norm `φ_{Q_p}`): if `φ_{Q_p}(α e_1 + β e_2) = |α| + |β|` and `x ∈ int(𝒫_{Q_p}(A))`, then some `a ∈ A` has
`a - x = α e_1 + β e_2` with `α, β > 0`. Otherwise, for `t > 0` with `x + t(e_1 + e_2) ∈ 𝒫_{Q_p}(A)`, the point
`x + (t/2)(e_1 + e_2)` is at least as close to every `a ∈ A`. -/
lemma exists_mem_sub_eq_of_mem_interior_flattenedParetoHull {A : Set Plane} {x e₁ e₂ : Plane}
    (hψ : ∀ α β : ℝ, φ.flattenedNorm p (α • e₁ + β • e₂) = |α| + |β|)
    (hspan : ∀ z : Plane, ∃ α β : ℝ, z = α • e₁ + β • e₂)
    (hx : x ∈ interior (φ.flattenedParetoHull p A)) :
    ∃ a ∈ A, ∃ α β : ℝ, 0 < α ∧ 0 < β ∧ a - x = α • e₁ + β • e₂ := by
  by_contra hcon
  push Not at hcon
  have hu : e₁ + e₂ ≠ 0 := by
    intro h
    have h1 := hψ 1 1
    have h0 := hψ 0 0
    rw [one_smul, one_smul, h] at h1
    rw [zero_smul, zero_smul, add_zero] at h0
    rw [h0] at h1
    norm_num at h1
  obtain ⟨t, ht, hmem⟩ := exists_pos_add_smul_mem_of_mem_interior hx (e₁ + e₂)
  have hne : x + (t / 2) • (e₁ + e₂) ≠ x + t • (e₁ + e₂) := by
    intro h
    have h' : (t / 2) • (e₁ + e₂) = t • (e₁ + e₂) := add_left_cancel h
    have := smul_left_injective ℝ hu h'
    linarith
  obtain ⟨a, ha, hlt⟩ := hmem _ hne
  obtain ⟨α, β, hαβ⟩ := hspan (a - x)
  have e1 : a - (x + t • (e₁ + e₂)) = (α - t) • e₁ + (β - t) • e₂ := by
    rw [show a - (x + t • (e₁ + e₂)) = (a - x) - t • (e₁ + e₂) by abel, hαβ]
    module
  have e2 : a - (x + (t / 2) • (e₁ + e₂)) = (α - t / 2) • e₁ + (β - t / 2) • e₂ := by
    rw [show a - (x + (t / 2) • (e₁ + e₂)) = (a - x) - (t / 2) • (e₁ + e₂) by abel, hαβ]
    module
  rw [e1, e2, hψ, hψ] at hlt
  have habs : ∀ γ : ℝ, |γ - t / 2| ≤ |γ - t| + t / 2 := by
    intro γ
    calc |γ - t / 2| = |(γ - t) + t / 2| := by ring_nf
      _ ≤ |γ - t| + |t / 2| := abs_add_le _ _
      _ = |γ - t| + t / 2 := by rw [abs_of_pos (by linarith : (0 : ℝ) < t / 2)]
  by_cases hα : 0 < α
  · by_cases hβ : 0 < β
    · exact hcon a ha α β hα hβ hαβ
    · push Not at hβ
      rw [abs_of_nonpos (by linarith : β - t ≤ 0), abs_of_nonpos (by linarith : β - t / 2 ≤ 0)] at hlt
      linarith [habs α]
  · push Not at hα
    rw [abs_of_nonpos (by linarith : α - t ≤ 0), abs_of_nonpos (by linarith : α - t / 2 ≤ 0)] at hlt
    linarith [habs β]

end ConeReduction

open ConeReduction

/-! ### Lemma 6.2 -/

/-- `Lemma62FlattenedConeStep`: the four cones `±Q_p = cone(±w_p, ±v_p)`, `±𝒬_p = cone(±v_p, ∓w_p)`, on each of
which `φ_{Q_p}` is the `ℓ¹` norm of the coordinates. -/
theorem lemma62FlattenedConeStep_holds : Lemma62FlattenedConeStep := by
  intro φ A p hp x hx
  have hK := cross_flatW_flatV_pos hp
  have hψ := flattenedNorm_smul_add_smul hp
  set w := φ.flatW p with hw
  set v := φ.flatV p with hv
  have hspan : ∀ z : Plane, ∃ α β : ℝ, z = α • w + β • v := fun z =>
    ⟨_, _, eq_cross_div_smul_add hK.ne' z⟩
  obtain ⟨y₁p, hy₁p, α₁, β₁, hα₁, hβ₁, e₁⟩ :=
    exists_mem_sub_eq_of_mem_interior_flattenedParetoHull hψ hspan hx
  obtain ⟨y₁m, hy₁m, α₂, β₂, hα₂, hβ₂, e₂⟩ :=
    exists_mem_sub_eq_of_mem_interior_flattenedParetoHull (e₁ := -w) (e₂ := -v)
      (fun a b => by rw [show a • -w + b • -v = (-a) • w + (-b) • v by module, hψ, abs_neg, abs_neg])
      (fun z => by obtain ⟨a, b, h⟩ := hspan z; exact ⟨-a, -b, by rw [h]; module⟩) hx
  obtain ⟨y₂p, hy₂p, α₃, β₃, hα₃, hβ₃, e₃⟩ :=
    exists_mem_sub_eq_of_mem_interior_flattenedParetoHull (e₁ := v) (e₂ := -w)
      (fun a b => by rw [show a • v + b • -w = (-b) • w + a • v by module, hψ, abs_neg, add_comm])
      (fun z => by obtain ⟨a, b, h⟩ := hspan z; exact ⟨b, -a, by rw [h]; module⟩) hx
  obtain ⟨y₂m, hy₂m, α₄, β₄, hα₄, hβ₄, e₄⟩ :=
    exists_mem_sub_eq_of_mem_interior_flattenedParetoHull (e₁ := -v) (e₂ := w)
      (fun a b => by rw [show a • -v + b • w = b • w + (-a) • v by module, hψ, abs_neg, add_comm])
      (fun z => by obtain ⟨a, b, h⟩ := hspan z; exact ⟨-b, a, by rw [h]; module⟩) hx
  refine ⟨y₁p, y₁m, y₂p, y₂m, ⟨?_, hy₁p⟩, ⟨?_, hy₁m⟩, ⟨?_, hy₂p⟩, ⟨?_, hy₂m⟩⟩
  · rw [mem_vadd_set_iff_sub_mem, e₁]
    refine mem_interior_flatCone_of_cross hp ?_ ?_
    · have e : cross v (α₁ • w + β₁ • v) = -(α₁ * cross w v) := by
        simp only [cross, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
      rw [e]; nlinarith [mul_pos hα₁ hK]
    · have e : cross w (α₁ • w + β₁ • v) = β₁ * cross w v := by
        simp only [cross, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
      rw [e]; positivity
  · rw [mem_vadd_set_iff_sub_mem, e₂, Set.mem_neg]
    refine mem_interior_flatCone_of_cross hp ?_ ?_
    · have e : cross v (-(α₂ • -w + β₂ • -v)) = -(α₂ * cross w v) := by
        simp only [cross, PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul]; ring
      rw [e]; nlinarith [mul_pos hα₂ hK]
    · have e : cross w (-(α₂ • -w + β₂ • -v)) = β₂ * cross w v := by
        simp only [cross, PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul]; ring
      rw [e]; positivity
  · rw [mem_vadd_set_iff_sub_mem, e₃]
    refine mem_interior_facetCone_of_cross hp ?_ ?_
    · have e : cross v (α₃ • v + β₃ • -w) = β₃ * cross w v := by
        simp only [cross, PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul]; ring
      rw [e]; positivity
    · have e : cross w (α₃ • v + β₃ • -w) = α₃ * cross w v := by
        simp only [cross, PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul]; ring
      rw [e]; positivity
  · rw [mem_vadd_set_iff_sub_mem, e₄, Set.mem_neg]
    refine mem_interior_facetCone_of_cross hp ?_ ?_
    · have e : cross v (-(α₄ • -v + β₄ • w)) = β₄ * cross w v := by
        simp only [cross, PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul]; ring
      rw [e]; positivity
    · have e : cross w (-(α₄ • -v + β₄ • w)) = α₄ * cross w v := by
        simp only [cross, PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul]; ring
      rw [e]; positivity

/-- **Lemma 6.2(ii)** (`Lemma62ConeConditionStep`) from Theorem 2.1. -/
theorem lemma62ConeConditionStep_of_thm21 (hdur : Thm21DurierStmt) : Lemma62ConeConditionStep := by
  intro φ A hA x p hp ⟨y₁p, y₁m, y₂p, y₂m, h1, h2, h3, h4⟩
  obtain ⟨g1, g2, g3, g4⟩ := four_of_mem h1.1 h2.1 h3.1 h4.1
  have mem : ∀ {y : Plane} {S : Set Plane}, y ∈ A → y - x ∈ S → A ∩ (x +ᵥ S) ≠ ∅ :=
    fun hy hS => Set.nonempty_iff_ne_empty.1 ⟨_, hy, mem_vadd_set_iff_sub_mem.2 hS⟩
  rw [(hdur φ A hA.isCompact).1 x]
  refine ⟨fun p' hp' => ?_, fun q hq => ?_⟩
  · rcases mem_interior_flatCone_of_four hp hp' g1 g2 g3 g4 with h | h | h | h
    · exact mem h1.2 h
    · exact mem h2.2 h
    · exact mem h3.2 h
    · exact mem h4.2 h
  · have hn : perp q ≠ 0 := perp_ne_zero fun h => zero_notMem_extremeSet φ (h ▸ hq)
    rw [interior_halfspace hn]
    rcases pos_inner_of_four hp hn g1 g2 g3 g4 with h | h | h | h
    · exact mem h1.2 h
    · exact mem h2.2 h
    · exact mem h3.2 h
    · exact mem h4.2 h

/-- **Lemma 6.2** (`lemma:cone-reduction`), from Theorem 2.1
(Durier, cited). -/
theorem lemma62 (hdur : Thm21DurierStmt) : Lemma62ConeReductionStmt :=
  lemma62_of_steps lemma62FlattenedConeStep_holds (lemma62ConeConditionStep_of_thm21 hdur)

/-! ### Lemma 6.3 -/

/-- `Lemma63FourConeDPPStep` from the dynamic programming principle (Proposition 2.1). -/
theorem lemma63FourConeDPPStep_of_dpp (hdpp : Prop21DPPStmt) : Lemma63FourConeDPPStep := by
  intro φ A hA ζ p hp m y₁p y₁m y₂p y₂m h1 h2 h3 h4 e1 e2 e3 e4
  obtain ⟨g1, g2, g3, g4⟩ := four_of_mem h1 h2 h3 h4
  rw [(hdpp φ A hA).1 ζ]
  refine le_min (le_iInf₂ fun p' hp' => ?_) (le_iInf₂ fun q hq => ?_)
  · rcases mem_interior_flatCone_of_four hp hp' g1 g2 g3 g4 with h | h | h | h
    · exact le_iSup₂_of_le y₁p (mem_vadd_set_iff_sub_mem.2 h) e1
    · exact le_iSup₂_of_le y₁m (mem_vadd_set_iff_sub_mem.2 h) e2
    · exact le_iSup₂_of_le y₂p (mem_vadd_set_iff_sub_mem.2 h) e3
    · exact le_iSup₂_of_le y₂m (mem_vadd_set_iff_sub_mem.2 h) e4
  · have hn : perp q ≠ 0 := perp_ne_zero fun h => zero_notMem_extremeSet φ (h ▸ hq)
    rw [interior_halfspace hn]
    rcases pos_inner_of_four hp hn g1 g2 g3 g4 with h | h | h | h
    · exact le_iSup₂_of_le y₁p (mem_vadd_set_iff_sub_mem.2 h) e1
    · exact le_iSup₂_of_le y₁m (mem_vadd_set_iff_sub_mem.2 h) e2
    · exact le_iSup₂_of_le y₂p (mem_vadd_set_iff_sub_mem.2 h) e3
    · exact le_iSup₂_of_le y₂m (mem_vadd_set_iff_sub_mem.2 h) e4

/-- `Lemma63LowerSemicontinuityStep`: the superlevel sets `{u_A ≥ k} = int(E_k(A))` (`k ≥ 1`) are open. -/
theorem lemma63LowerSemicontinuityStep_holds : Lemma63LowerSemicontinuityStep := by
  intro φ A hA z d
  set k := (height φ A z).toNat
  have hk : height φ A z = k := (ENat.coe_toNat (height_ne_top hA z)).symm
  rcases Nat.eq_zero_or_pos k with h0 | hpos
  · refine ⟨1, one_pos, ?_⟩
    rw [hk, h0, Nat.cast_zero]
    exact zero_le
  · have hz : z ∈ interior (interior (peel φ A k)) := by
      rw [interior_interior]
      exact (mem_interior_peel_iff_le_height A z hpos).2 hk.ge
    obtain ⟨t, ht, hmem⟩ := exists_pos_add_smul_mem_of_mem_interior hz d
    exact ⟨t, ht, hk ▸ (mem_interior_peel_iff_le_height A _ hpos).1 hmem⟩


/-- **Lemma 6.3, corrected** (`lemma:force-peel`), from
Theorem 2.1 (Durier, cited) through the dynamic programming principle (Proposition 2.1). -/
theorem lemma63Corrected (hdur : Thm21DurierStmt) : Lemma63ForcePeelCorrectedStmt :=
  lemma63Corrected_of_steps (lemma63FourConeDPPStep_of_dpp (prop21_of_thm21 hdur))
    lemma63LowerSemicontinuityStep_holds

end ParetoPeeling
