import ParetoPeeling.Statements.Section2
import ParetoPeeling.Infra.ParetoHull

/-! # Steps of the proof of Corollary 2.1 (`cor:-constrained-convex-hull`)

The proof of Corollary 2.1 uses Theorem 2.1 (cited), Proposition 2.3
(`prop:key-duality`), eq. `eq:negation-thing` (`PlanarNorm.flatCone_neg`,
`PlanarNorm.neg_mem_cornerSet_iff` of `ParetoPeeling.Infra.NormGeometry`) and two further claims, stated here as steps
and proved:

* `Cor21SeparationStep` ("classical separation theorems for convex sets",
  [Rockafellar, Section 11], [Schneider, Section 1.3]): `x ∈ int(conv(A))` iff `A ∩ (x + int(H_{q^⊥})) ≠ ∅` for
  every `q ∈ ℝ² \ {0}` (`cor21SeparationStep`; Mathlib's `geometric_hahn_banach_open_point` when
  `int(conv(A)) ≠ ∅`, an orthogonal vector to the affine span of `A` otherwise);
* `Cor21DecompositionStep` (eq. `eq:decomposition_round_flat`):
  `ℝ² = cone(ℰ) ∪ ⋃_{p ∈ 𝒩*} 𝒬_p` (`cor21DecompositionStep`: a point of `{φ = 1}` which is not extreme lies in
  the interior of a segment of `{φ = 1}`, which is contained in a facet `∂φ*(p)` with `#∂φ*(p) > 1`).

* `cor21_of_steps`: Theorem 2.1, Proposition 2.3 and the two steps give `Cor21Stmt`;
* `cor21_of_thm21`: Theorem 2.1 and Proposition 2.3 give `Cor21Stmt`.

The printed proof writes `x ∈ 𝒫(A)` for `x ∈ int(𝒫(A))`, the hypothesis of the "only if"
direction; it is read so. Only the first (general) part of Theorem 2.1 is used.
-/

open scoped InnerProductSpace Pointwise

namespace ParetoPeeling

/-- **Step of Corollary 2.1** (separation theorems for convex
sets, [Rockafellar, Section 11], [Schneider, Section 1.3]): `x ∈ int(conv(A))` iff
`A ∩ (x + int(H_{q^⊥})) ≠ ∅` for every `q ∈ ℝ² \ {0}`. Stated for every `A ⊆ ℝ²` (the corollary uses compact
`A`). -/
def Cor21SeparationStep : Prop :=
  ∀ (A : Set Plane) (x : Plane), x ∈ interior (convexHull ℝ A) ↔
    ∀ q : Plane, q ≠ 0 → A ∩ (x +ᵥ interior (halfspace (perp q))) ≠ ∅

/-- **Step of Corollary 2.1** (eq. `eq:decomposition_round_flat`):
`ℝ² = cone(ℰ) ∪ ⋃_{p ∈ 𝒩*} 𝒬_p`. -/
def Cor21DecompositionStep : Prop :=
  ∀ (φ : PlanarNorm) (q : Plane), q ∈ coneOf φ.extremeSet ∨ ∃ p ∈ φ.cornerSet, q ∈ φ.facetCone p

/-! ### The separation step -/

/-- If `A ∩ (x + int(H_v)) = ∅` with `v ≠ 0`, then `⟨v, a - x⟩ ≤ 0` for every `a ∈ A`. -/
lemma inner_sub_nonpos_of_inter_eq_empty {A : Set Plane} {x v : Plane} (hv : v ≠ 0)
    (h : A ∩ (x +ᵥ interior (halfspace v)) = ∅) {a : Plane} (ha : a ∈ A) : ⟪v, a - x⟫_ℝ ≤ 0 := by
  by_contra hlt
  have hmem : a ∈ A ∩ (x +ᵥ interior (halfspace v)) := by
    refine ⟨ha, mem_vadd_set_iff_sub_mem.mpr ?_⟩
    rw [interior_halfspace hv]
    exact lt_of_not_ge hlt
  rw [h] at hmem
  exact hmem

/-- Converse: if `⟨v, a - x⟩ ≤ 0` for every `a ∈ A`, then `A ∩ (x + int(H_v)) = ∅`. -/
lemma inter_eq_empty_of_inner_sub_nonpos {A : Set Plane} {x v : Plane} (hv : v ≠ 0)
    (h : ∀ a ∈ A, ⟪v, a - x⟫_ℝ ≤ 0) : A ∩ (x +ᵥ interior (halfspace v)) = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  rintro a ⟨ha, hax⟩
  rw [mem_vadd_set_iff_sub_mem, interior_halfspace hv] at hax
  exact (h a ha).not_gt hax

/-- **Separation** (`Cor21SeparationStep`). -/
theorem cor21SeparationStep : Cor21SeparationStep := by
  intro A x
  constructor
  · -- an interior point of `conv(A)` sees `A` in every open halfplane through it
    intro hx q hq h
    have hv : perp q ≠ 0 := by
      intro h0
      apply hq
      have h1 := congrArg (fun z : Plane => z 0) h0
      have h2 := congrArg (fun z : Plane => z 1) h0
      simp only [perp_zero_coord, perp_one_coord, PiLp.zero_apply] at h1 h2
      rw [plane_ext_iff]
      exact ⟨by simpa using h2, by simpa using h1⟩
    set v := perp q
    have hsub : convexHull ℝ A ⊆ {a : Plane | ⟪v, a - x⟫_ℝ ≤ 0} := by
      refine convexHull_min (fun a ha => inner_sub_nonpos_of_inter_eq_empty hv h ha) ?_
      intro a ha b hb s t hs ht hst
      simp only [Set.mem_setOf_eq, inner_sub_right, inner_add_right, inner_smul_right] at ha hb ⊢
      have e : s * ⟪v, x⟫_ℝ + t * ⟪v, x⟫_ℝ = ⟪v, x⟫_ℝ := by rw [← add_mul, hst, one_mul]
      nlinarith [mul_nonneg hs (sub_nonneg.mpr ha), mul_nonneg ht (sub_nonneg.mpr hb)]
    obtain ⟨t, ht, hmem⟩ := exists_pos_add_smul_mem_of_mem_interior hx v
    have h1 := hsub hmem
    simp only [Set.mem_setOf_eq, add_sub_cancel_left, inner_smul_right] at h1
    have hv2 : 0 < ⟪v, v⟫_ℝ := real_inner_self_pos.mpr hv
    nlinarith
  · intro h
    by_contra hx
    -- a nonzero `v` with `⟨v, a - x⟩ ≤ 0` on `A`
    obtain ⟨v, hv0, hv⟩ : ∃ v : Plane, v ≠ 0 ∧ ∀ a ∈ A, ⟪v, a - x⟫_ℝ ≤ 0 := by
      by_cases hne : (interior (convexHull ℝ A)).Nonempty
      · obtain ⟨f, hf⟩ := geometric_hahn_banach_open_point (convex_convexHull ℝ A).interior
          isOpen_interior hx
        set v := (InnerProductSpace.toDual ℝ Plane).symm f
        have hfv : ∀ z, ⟪v, z⟫_ℝ = f z := fun z => InnerProductSpace.toDual_symm_apply
        refine ⟨v, ?_, fun a ha => ?_⟩
        · intro hv
          obtain ⟨y, hy⟩ := hne
          have := hf y hy
          rw [← hfv, ← hfv, hv, inner_zero_left, inner_zero_left] at this
          exact lt_irrefl _ this
        · have hcl : closure (interior (convexHull ℝ A)) ⊆ {z | f z ≤ f x} :=
            closure_minimal (fun z hz => (hf z hz).le) (isClosed_le f.continuous continuous_const)
          rw [(convex_convexHull ℝ A).closure_interior_eq_closure_of_nonempty_interior hne] at hcl
          have hfa : f a ≤ f x := hcl (subset_closure (subset_convexHull ℝ A ha))
          rw [inner_sub_right, hfv, hfv]
          linarith
      · rcases A.eq_empty_or_nonempty with hA | ⟨a₀, ha₀⟩
        · exact ⟨pt 1 0, pt_one_zero_ne_zero, by simp [hA]⟩
        have hspan : affineSpan ℝ A ≠ ⊤ := by
          intro htop
          apply hne
          rw [(convex_convexHull ℝ A).interior_nonempty_iff_affineSpan_eq_top, affineSpan_convexHull]
          exact htop
        have hdir : (affineSpan ℝ A).direction ≠ ⊤ := fun h =>
          hspan ((AffineSubspace.direction_eq_top_iff_of_nonempty
            ⟨a₀, subset_affineSpan ℝ A ha₀⟩).mp h)
        have hperp : (affineSpan ℝ A).directionᗮ ≠ ⊥ := fun h =>
          hdir (Submodule.orthogonal_eq_bot_iff.mp h)
        obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hperp
        have hconst : ∀ a ∈ A, ⟪w, a - a₀⟫_ℝ = 0 := fun a ha =>
          Submodule.inner_left_of_mem_orthogonal
            (AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ A ha)
              (subset_affineSpan ℝ A ha₀)) hw
        have hsplit : ∀ a ∈ A, ⟪w, a - x⟫_ℝ = ⟪w, a₀ - x⟫_ℝ := by
          intro a ha
          have : a - x = (a - a₀) + (a₀ - x) := by abel
          rw [this, inner_add_right, hconst a ha, zero_add]
        by_cases hs : ⟪w, a₀ - x⟫_ℝ ≤ 0
        · exact ⟨w, hw0, fun a ha => (hsplit a ha).trans_le hs⟩
        · refine ⟨-w, neg_ne_zero.mpr hw0, fun a ha => ?_⟩
          rw [inner_neg_left, hsplit a ha]
          linarith
    -- `v = q^⊥` with `q = (v₂, -v₁) ≠ 0`
    have hq0 : pt (v 1) (-v 0) ≠ 0 := by
      intro h0
      apply hv0
      have h1 := congrArg (fun z : Plane => z 0) h0
      have h2 := congrArg (fun z : Plane => z 1) h0
      simp only [pt_zero, pt_one, PiLp.zero_apply, neg_eq_zero] at h1 h2
      rw [plane_ext_iff]
      exact ⟨by simpa using h2, by simpa using h1⟩
    apply h _ hq0
    rw [perp_pt_eq]
    exact inter_eq_empty_of_inner_sub_nonpos hv0 hv

/-! ### The decomposition step -/

/-- A point `u` of the unit sphere `{φ = 1}` is an extreme point of `{φ ≤ 1}` or lies in a facet cone `𝒬_p`,
`p ∈ 𝒩*` (`{φ = 1}` is the union of the facets and of `ℰ`). -/
lemma mem_extremeSet_or_mem_facetCone (φ : PlanarNorm) {u : Plane} (hu : φ u = 1) :
    u ∈ φ.extremeSet ∨ ∃ p ∈ φ.cornerSet, u ∈ φ.facetCone p := by
  by_cases he : u ∈ φ.extremeSet
  · exact Or.inl he
  right
  obtain ⟨r, hr1, hru⟩ := φ.exists_dualNorm_le_one_inner_eq u
  have hr : φ.dualNorm r = 1 := by
    refine le_antisymm hr1 ?_
    have := φ.inner_le_dualNorm_mul r u
    rw [hru, hu, mul_one] at this
    exact this
  rw [PlanarNorm.extremeSet, mem_extremePoints] at he
  push Not at he
  obtain ⟨a, ha, b, hb, hab, hne⟩ := he (by simp [hu])
  obtain ⟨θ, θ', hθ, hθ', hsum, hcomb⟩ := hab
  simp only [Set.mem_setOf_eq] at ha hb
  have hra : ⟪r, a⟫_ℝ ≤ 1 := (φ.inner_le_dualNorm_mul r a).trans (by rw [hr, one_mul]; exact ha)
  have hrb : ⟪r, b⟫_ℝ ≤ 1 := (φ.inner_le_dualNorm_mul r b).trans (by rw [hr, one_mul]; exact hb)
  have hcomb' : θ * ⟪r, a⟫_ℝ + θ' * ⟪r, b⟫_ℝ = 1 := by
    rw [← inner_smul_right, ← inner_smul_right, ← inner_add_right, hcomb, hru, hu]
  have hra1 : ⟪r, a⟫_ℝ = 1 := by nlinarith
  have hrb1 : ⟪r, b⟫_ℝ = 1 := by nlinarith
  have hsub : ∀ c : Plane, φ c ≤ 1 → ⟪r, c⟫_ℝ = 1 → c ∈ subdiff φ.dualNorm r := by
    intro c hc hrc
    rw [φ.subdiff_dualNorm_eq hr]
    refine ⟨le_antisymm hc ?_, hrc⟩
    have := φ.inner_le_dualNorm_mul r c
    rw [hrc, hr, one_mul] at this
    exact this
  have hab' : a ≠ b := by
    intro hab'
    subst hab'
    have hua : u = a := by rw [← hcomb, ← add_smul, hsum, one_smul]
    exact hne hua.symm hua.symm
  refine ⟨r, ⟨hr, fun hss => hab' (hss (hsub a ha hra1) (hsub b hb hrb1))⟩, ?_⟩
  rw [PlanarNorm.mem_facetCone_iff, real_inner_comm, hru]

/-- **Decomposition** `ℝ² = cone(ℰ) ∪ ⋃_{p ∈ 𝒩*} 𝒬_p` (`Cor21DecompositionStep`, eq.
`eq:decomposition_round_flat`). -/
theorem cor21DecompositionStep : Cor21DecompositionStep := by
  intro φ q
  rcases eq_or_ne q 0 with rfl | hq
  · have hu := φ.apply_inv_smul_self pt_one_zero_ne_zero
    rcases mem_extremeSet_or_mem_facetCone φ hu with he | ⟨p, hp, -⟩
    · exact Or.inl ⟨0, le_rfl, _, he, by simp⟩
    · exact Or.inr ⟨p, hp, by simp [PlanarNorm.mem_facetCone_iff]⟩
  · have hu := φ.apply_inv_smul_self hq
    have hqu : q = φ q • ((φ q)⁻¹ • q) := by
      rw [smul_smul, mul_inv_cancel₀ (φ.apply_pos hq).ne', one_smul]
    rcases mem_extremeSet_or_mem_facetCone φ hu with he | ⟨p, hp, hup⟩
    · exact Or.inl ⟨φ q, apply_nonneg φ.toSeminorm q, _, he, hqu⟩
    · refine Or.inr ⟨p, hp, ?_⟩
      rw [hqu]
      exact φ.smul_mem_facetCone (apply_nonneg φ.toSeminorm q) hup

/-- `0 ∉ ℰ`: `0` is the midpoint of `e` and `-e` for any unit vector `e`. -/
lemma zero_notMem_extremeSet (φ : PlanarNorm) : (0 : Plane) ∉ φ.extremeSet := by
  intro h
  rw [PlanarNorm.extremeSet, mem_extremePoints] at h
  set e : Plane := (φ (pt 1 0))⁻¹ • pt 1 0
  have he : φ e = 1 := φ.apply_inv_smul_self pt_one_zero_ne_zero
  have he' : φ (-e) = 1 := by rw [map_neg_eq_map φ.toSeminorm]; exact he
  have hseg : (0 : Plane) ∈ openSegment ℝ e (-e) :=
    ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by rw [smul_neg, add_neg_cancel]⟩
  have h0 := (h.2 e (by simp [he]) (-e) (by simp [he']) hseg).1
  rw [h0, map_zero] at he
  exact zero_ne_one he

/-! ### Corollary 2.1 -/

/-- **Corollary 2.1 from its steps**: Theorem 2.1, Proposition 2.3,
the separation step and the decomposition step give `Cor21Stmt`. -/
theorem cor21_of_steps (hdur : Thm21DurierStmt) (hdual : Prop23KeyDualityStmt)
    (hsep : Cor21SeparationStep) (hdec : Cor21DecompositionStep) : Cor21Stmt := by
  intro φ A hA x
  have hthm := (hdur φ A hA).1 x
  constructor
  · -- "only if" 
    intro hx
    obtain ⟨hi, hq⟩ := hthm.mp hx
    refine ⟨hi, (hsep A x).mpr fun q hq0 => ?_⟩
    rcases hdec φ q with ⟨c, hc, e, he, rfl⟩ | ⟨p, hp, hqp⟩
    · -- `q ∈ cone(ℰ)`: homogeneity
      have hc0 : 0 < c := lt_of_le_of_ne hc fun h => hq0 (by rw [← h, zero_smul])
      rw [perp_smul, halfspace_smul_of_pos hc0]
      exact hq e he
    · -- `q ∈ 𝒬_p`: `q^⊥ ∈ Q_p^*` (Proposition 2.3), so `Q_{-p} = -Q_p ⊆ H_{q^⊥}`
      have hξ : perp (-perp q) = q := by
        rw [plane_ext_iff]
        simp
      have hdualq : perp q ∈ φ.flatDualCone p := by
        have := ((hdual φ p hp (-perp q)).1).mpr (by rw [hξ]; exact hqp)
        rwa [neg_neg] at this
      have hsubset : φ.flatCone (-p) ⊆ halfspace (perp q) := by
        rw [PlanarNorm.flatCone_neg]
        intro z hz
        rw [Set.mem_neg] at hz
        have h1 : ⟪perp q, -z⟫_ℝ ≤ 0 := by
          have := hdualq
          simp only [PlanarNorm.flatDualCone, Set.mem_iInter] at this
          exact this (-z) hz
        show 0 ≤ ⟪perp q, z⟫_ℝ
        rw [inner_neg_right] at h1
        linarith
      obtain ⟨a, ha⟩ := Set.nonempty_iff_ne_empty.mpr
        (hi (-p) (PlanarNorm.neg_mem_cornerSet_iff.mpr hp))
      refine Set.nonempty_iff_ne_empty.mp ⟨a, ha.1, ?_⟩
      exact Set.vadd_set_mono (interior_mono hsubset) ha.2
  · -- "if" 
    rintro ⟨hi, hii⟩
    refine hthm.mpr ⟨hi, fun q hq => ?_⟩
    have hq0 : q ≠ 0 := fun h => zero_notMem_extremeSet φ (h ▸ hq)
    exact (hsep A x).mp hii q hq0

/-- **Corollary 2.1** (`cor:-constrained-convex-hull`) from Theorem 2.1 (`Thm21DurierStmt`, cited) and
Proposition 2.3 (`Prop23KeyDualityStmt`). -/
theorem cor21_of_thm21 (hdur : Thm21DurierStmt) (hdual : Prop23KeyDualityStmt) : Cor21Stmt :=
  cor21_of_steps hdur hdual cor21SeparationStep cor21DecompositionStep

end ParetoPeeling
