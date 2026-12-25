import ParetoPeeling.Statements.Section6
import ParetoPeeling.Infra.ParetoHull

/-! # Lemma 6.3 (corrected): steps

Lemma 6.3 (`lemma:force-peel`), in the corrected form
`Lemma63ForcePeelCorrectedStmt` (strict chains in the open rectangle; see `ParetoPeeling.Statements.Section6` for why the
printed form is false). Steps:

* `Lemma63FourConeDPPStep` ("By eq. `eq:cone-peeling-upper-bound`, Lemma 6.2, and the dynamic
  programming principle"): if each of the four open cones `ζ ± int(Q_p)`, `ζ ± int(𝒬_p)` contains a point `y`
  with `u_A(y) + 1_A(y) ≥ m`, then `u_A(ζ) ≥ m`. The four cones serve every cone of the dynamic programming
  principle (Proposition 2.1) exactly as in the proof of Lemma 6.2(i).
* `Lemma63LowerSemicontinuityStep`: `u_A` is lower semicontinuous (its superlevel sets are the open sets
  `int(E_k(A))`), in the form used: `u_A(z) ≤ u_A(z + t d)` for some `t > 0`. It is needed for the empty chain:
  the printed step `i = 0` with `n = 0` (`x_1 = x`) uses `z ∈ x - int(Q_p)`, which fails when `z` and `x` share a
  coordinate; `u_A(z) ≤ u_A(z - t(1,1))` and `z - t(1,1) ∈ ζ - int(Q_p)` for every `ζ ∈ R_z` repair it.

`lemma63Corrected_of_steps` is the induction along a strict chain
`z < x_1 < ⋯ < x_n < x` in `int(R_z) ∩ A`: `u_A(x_{i+1}) ≥ min(u_A(x_i) + 1, u_A(x) + 1)` (the cone
`x_{i+1} - int(Q_p)` is served by `x_i ∈ A`, the three others by `y_1, y_2^±`), so
`u_A(x) ≥ min(u_A(z) + n, u_A(x) + 1)`, and `u_A(x) < u_A(x) + 1` because `u_A(x) ≤ #A < ∞`.
-/

open scoped Pointwise

namespace ParetoPeeling

/-- **Step of Lemma 6.3** ("By eq. `eq:cone-peeling-upper-bound`,
Lemma 6.2, and the dynamic programming principle"): for `A` finite and `p ∈ 𝒩*`, if
`y_1^± ∈ ζ ± int(Q_p)` and `y_2^± ∈ ζ ± int(𝒬_p)` all satisfy `u_A(y) + 1_A(y) ≥ m`, then `u_A(ζ) ≥ m`. -/
def Lemma63FourConeDPPStep : Prop :=
  ∀ (φ : PlanarNorm) (A : Set Plane), A.Finite → ∀ ζ : Plane, ∀ p ∈ φ.cornerSet, ∀ m : ℕ∞,
    ∀ y₁p y₁m y₂p y₂m : Plane,
      y₁p ∈ ζ +ᵥ interior (φ.flatCone p) → y₁m ∈ ζ +ᵥ -interior (φ.flatCone p) →
      y₂p ∈ ζ +ᵥ interior (φ.facetCone p) → y₂m ∈ ζ +ᵥ -interior (φ.facetCone p) →
      m ≤ height φ A y₁p + A.indicator (fun _ => (1 : ℕ∞)) y₁p →
      m ≤ height φ A y₁m + A.indicator (fun _ => (1 : ℕ∞)) y₁m →
      m ≤ height φ A y₂p + A.indicator (fun _ => (1 : ℕ∞)) y₂p →
      m ≤ height φ A y₂m + A.indicator (fun _ => (1 : ℕ∞)) y₂m →
      m ≤ height φ A ζ

/-- **Step of Lemma 6.3** (lower semicontinuity of the height function `u_A`, eq. `eq:height`; not spelled out in
the paper, needed for the empty chain): for `A` finite, every point `z` and every direction `d`,
`u_A(z) ≤ u_A(z + t d)` for some `t > 0`. -/
def Lemma63LowerSemicontinuityStep : Prop :=
  ∀ (φ : PlanarNorm) (A : Set Plane), A.Finite → ∀ z d : Plane,
    ∃ t : ℝ, 0 < t ∧ height φ A z ≤ height φ A (z + t • d)

/-- The open quadrant: `int([0, ∞)²) = (0, ∞)²`. -/
lemma interior_nonnegQuadrant : interior nonnegQuadrant = {z : Plane | 0 < z 0 ∧ 0 < z 1} := by
  apply Set.Subset.antisymm
  · intro z hz
    obtain ⟨t, ht, h0⟩ := exists_pos_add_smul_mem_of_mem_interior hz (-pt 1 0)
    obtain ⟨t', ht', h1⟩ := exists_pos_add_smul_mem_of_mem_interior hz (-pt 0 1)
    simp only [nonnegQuadrant, Set.mem_setOf_eq, PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply,
      pt_zero, pt_one, smul_eq_mul] at h0 h1
    constructor <;> linarith [h0.1, h1.2]
  · have hc : ∀ i : Fin 2, Continuous fun z : Plane => z i := fun i =>
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) i).continuous
    refine interior_maximal (fun z hz => ⟨hz.1.le, hz.2.le⟩) ?_
    exact (isOpen_lt continuous_const (hc 0)).inter (isOpen_lt continuous_const (hc 1))

/-- A point of the open rectangle `int([z, x])` is strictly below `x` in both coordinates. -/
lemma lt_of_mem_interior_rect {z x c : Plane} (hc : c ∈ interior (rect z x)) : c 0 < x 0 ∧ c 1 < x 1 := by
  obtain ⟨t, ht, h⟩ := exists_pos_add_smul_mem_of_mem_interior hc (pt 1 1)
  simp only [rect, Set.mem_setOf_eq, PiLp.add_apply, PiLp.smul_apply, pt_zero, pt_one, smul_eq_mul,
    mul_one] at h
  constructor <;> linarith [h.2.1, h.2.2.2]

/-- **Lemma 6.3, corrected**, from its steps. -/
theorem lemma63Corrected_of_steps (hD : Lemma63FourConeDPPStep) (hL : Lemma63LowerSemicontinuityStep) :
    Lemma63ForcePeelCorrectedStmt := by
  intro φ A hA x p hp hQ z hzx ⟨y₁, y₂p, y₂m, hy₁, hy₂p, hy₂m, hmin⟩
  set u := height φ A with hu
  set Q := interior nonnegQuadrant with hQdef
  have hux : u x ≠ ⊤ := height_ne_top hA x
  have hint : interior (φ.flatCone p) = Q := by rw [hQ]
  -- the dynamic programming step at a point `ζ` of the rectangle, with the cone `ζ - int(Q_p)` served by `y`
  have step : ∀ ζ ∈ rect z x, ∀ y : Plane, ζ - y ∈ Q →
      min (u y + A.indicator (fun _ => (1 : ℕ∞)) y) (u x + 1) ≤ u ζ := by
    intro ζ hζ y hy
    have hbig : ∀ y', u x + 1 ≤ u y' → min (u y + A.indicator (fun _ => (1 : ℕ∞)) y) (u x + 1) ≤
        u y' + A.indicator (fun _ => (1 : ℕ∞)) y' :=
      fun y' h => (min_le_right _ _).trans (h.trans le_self_add)
    refine hD φ A hA ζ p hp _ y₁ y y₂p y₂m (Set.mem_iInter₂.1 hy₁ ζ hζ) ?_ (Set.mem_iInter₂.1 hy₂p ζ hζ)
      (Set.mem_iInter₂.1 hy₂m ζ hζ) (hbig y₁ (hmin.trans (min_le_left _ _))) (min_le_left _ _)
      (hbig y₂p (hmin.trans ((min_le_right _ _).trans (min_le_left _ _))))
      (hbig y₂m (hmin.trans ((min_le_right _ _).trans (min_le_right _ _))))
    rw [mem_vadd_set_iff_sub_mem, Set.mem_neg, neg_sub, hint]
    exact hy
  -- the empty chain: `u_A(z) ≤ u_A(ζ)` up to the cap `u_A(x) + 1`, by lower semicontinuity at `z`
  have base : ∀ ζ ∈ rect z x, min (u z) (u x + 1) ≤ u ζ := by
    intro ζ hζ
    obtain ⟨t, ht, hzt⟩ := hL φ A hA z (-pt 1 1)
    have hmem : ζ - (z + t • -pt 1 1) ∈ Q := by
      rw [hQdef, interior_nonnegQuadrant]
      obtain ⟨h0, -, h1, -⟩ := hζ
      simp only [Set.mem_setOf_eq, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply, pt_zero,
        pt_one, smul_eq_mul]
      constructor <;> linarith
    exact (min_le_min_right _ (hzt.trans le_self_add)).trans (step ζ hζ _ hmem)
  -- the induction along a strict chain
  have hQlt : ∀ c c' : Plane, ConeLE Q c c' → c 0 < c' 0 := by
    intro c c' h
    have h' : c' - c ∈ Q := h
    rw [hQdef, interior_nonnegQuadrant] at h'
    have := h'.1
    simp only [PiLp.sub_apply] at this
    linarith
  have key : ∀ n : ℕ, ∀ C : Finset Plane, C.card = n → (↑C : Set Plane) ⊆ interior (rect z x) ∩ A →
      IsChain (ConeLE Q) (↑C : Set Plane) → ∀ ζ ∈ rect z x, (∀ c ∈ C, ConeLE Q c ζ) →
      min (u z + n) (u x + 1) ≤ u ζ := by
    intro n
    induction n with
    | zero =>
      intro C _ _ _ ζ hζ _
      simpa using base ζ hζ
    | succ n ih =>
      intro C hC hCA hch ζ hζ hlt
      have hne : C.Nonempty := Finset.card_pos.1 (by omega)
      obtain ⟨c, hcC, hcmax⟩ := Finset.exists_max_image C (fun c : Plane => c 0) hne
      have hcA := hCA hcC
      have hbelow : ∀ c' ∈ C.erase c, ConeLE Q c' c := by
        intro c' hc'
        obtain ⟨hne', hc'C⟩ := Finset.mem_erase.1 hc'
        rcases hch hc'C hcC hne' with h | h
        · exact h
        · exact absurd (hcmax c' hc'C) (not_le.2 (hQlt c c' h))
      have hR : c ∈ rect z x := interior_subset hcA.1
      have ih' := ih (C.erase c) (by rw [Finset.card_erase_of_mem hcC, hC]; rfl)
        (fun c' hc' => hCA (Finset.mem_of_mem_erase hc'))
        (hch.mono (fun c' hc' => Finset.mem_of_mem_erase hc')) c hR hbelow
      have hstep := step ζ hζ c (hlt c hcC)
      rw [Set.indicator_of_mem hcA.2] at hstep
      refine le_trans ?_ hstep
      refine le_min ?_ (min_le_right _ _)
      calc min (u z + ((n + 1 : ℕ) : ℕ∞)) (u x + 1) ≤ min (u z + n + 1) (u x + 1 + 1) :=
            min_le_min (by push_cast; rw [add_assoc]) le_self_add
        _ = min (u z + n) (u x + 1) + 1 := min_add_add_right _ _ _
        _ ≤ u c + 1 := by gcongr
  -- conclusion
  have hxR : x ∈ rect z x := ⟨hzx.1, le_rfl, hzx.2, le_rfl⟩
  have hcap : ∀ k : ℕ∞, min k (u x + 1) ≤ u x → k ≤ u x := by
    intro k hk
    rcases min_le_iff.1 hk with h | h
    · exact h
    · exact absurd ((ENat.add_one_le_iff hux).1 h) (lt_irrefl _)
  have hzx' : u z ≤ u x := hcap _ (by simpa using key 0 ∅ rfl (by simp) (by simp) x hxR (by simp))
  rw [← add_tsub_cancel_of_le hzx']
  gcongr
  refine iSup_le fun C => iSup_le fun hCS => iSup_le fun hch => ?_
  have hfin : C.Finite := hA.subset (hCS.trans Set.inter_subset_right)
  rw [hfin.encard_eq_coe_toFinset_card]
  refine ENat.le_sub_of_add_le_left (height_ne_top hA z) (hcap _ ?_)
  refine key _ hfin.toFinset rfl (by simpa using hCS) (by simpa using hch) x hxR fun c hc => ?_
  have hcR := (hCS ((Set.Finite.mem_toFinset hfin).1 hc)).1
  obtain ⟨h0, h1⟩ := lt_of_mem_interior_rect hcR
  show x - c ∈ Q
  rw [hQdef, interior_nonnegQuadrant]
  simp only [Set.mem_setOf_eq, PiLp.sub_apply]
  constructor <;> linarith

end ParetoPeeling
