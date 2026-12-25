import ParetoPeeling.Statements.Section2
import ParetoPeeling.Steps.Sec2.Prop25

/-! # Steps of the proof of Proposition 2.6 (continuity of `H̄_φ`)

The proof of Proposition 2.6 is split into three steps; the
reduction `prop26_of_steps` combines them with Proposition 2.5 (`Prop25Stmt`):

* `Prop26LowerSemicontinuousStep`: `H̄_φ` is lower semicontinuous, being the supremum of a family of
  continuous functions (stated for the `EReal`-valued `PlanarNorm.effHamiltonianE`, where it holds unconditionally);
* `Prop26AlternativeStep` (eq. `eq:alternative`, from Propositions 2.3 and 2.4, as used):
  on `Q_p^*`, `H̄_φ` is the single term `⟨ξ, v_p⟩⟨ξ, w_p⟩/|v_p × w_p|` (`PlanarNorm.cornerTerm`), hence continuous there;
* `Prop26AttainedStep` (Proposition 2.4 (i), as used): if `H̄_φ(ξ) > 0`, the supremum is
  attained at some `p ∈ 𝒩*` with `ξ ∈ Q_p^*` (at most two terms are positive, and the term of `-p` equals that of
  `p` while `Q_{-p}^* = -Q_p^*`).

`Prop26AlternativeStep` and `Prop26AttainedStep` are reduced to Propositions 2.3-2.4 in
`prop26AlternativeStep_of_steps` and `prop26AttainedStep_of_prop24`; `prop26_of_prop23_prop24_prop25` assembles
Proposition 2.6 from Propositions 2.3-2.5 and the lower semicontinuity step.

**Reported issue.** The dichotomy "either `H̄_φ(ξ_n) → 0` or else `H̄_φ(ξ_n) ≥ M` for some `M > 0`
and sufficiently large `n`" is not exhaustive (e.g. `H̄_φ(ξ_n)` alternating between `0` and `1`); it holds
after passing to subsequences. `prop26_of_steps` avoids sequences: it proves upper semicontinuity at `ξ₀` directly,
for each level `y > H̄_φ(ξ₀)` using the finite set `𝒩*_{‖ξ₀‖+1, y}` of Proposition 2.5, the closed cones `Q_p^*` and
the continuity of the terms; lower semicontinuity is the first step.
-/

open scoped InnerProductSpace Topology
open Filter

namespace ParetoPeeling

namespace PlanarNorm

variable (φ : PlanarNorm)

/-- The term `⟨ξ, v_p⟩⟨ξ, w_p⟩ / |v_p × w_p|` of the effective Hamiltonian (eq. `eq:effective-hamiltonian`).
No division by zero for `p ∈ 𝒩*`, where `w_p × v_p > 0`
(`PlanarNorm.isFlatConeBasis_flatW_flatV`). -/
noncomputable def cornerTerm (p ξ : Plane) : ℝ :=
  ⟪ξ, φ.flatV p⟫_ℝ * ⟪ξ, φ.flatW p⟫_ℝ / |cross (φ.flatV p) (φ.flatW p)|

variable {φ}

lemma continuous_cornerTerm (p : Plane) : Continuous (φ.cornerTerm p) := by
  unfold cornerTerm
  exact ((continuous_id.inner continuous_const).mul (continuous_id.inner continuous_const)).div_const _

lemma isClosed_flatDualCone (p : Plane) : IsClosed (φ.flatDualCone p) :=
  isClosed_biInter fun _ _ => isClosed_le (continuous_id.inner continuous_const) continuous_const

/-- If `H̄_φ` is finite everywhere, the `EReal`-valued `H̄_φ` is the coercion of the real-valued one. -/
lemma effHamiltonianE_eq_coe (h : ∀ ξ, φ.effHamiltonianE ξ ≠ ⊤) (ξ : Plane) :
    φ.effHamiltonianE ξ = (φ.effHamiltonian ξ : EReal) :=
  (EReal.coe_toReal (h ξ) (ne_bot_of_gt (EReal.bot_lt_zero.trans_le (zero_le_effHamiltonianE ξ)))).symm

end PlanarNorm

/-- **Step of Proposition 2.6**: `H̄_φ` is lower semicontinuous, being
the supremum of a family of continuous functions. -/
def Prop26LowerSemicontinuousStep : Prop :=
  ∀ φ : PlanarNorm, LowerSemicontinuous φ.effHamiltonianE

/-- **Step of Proposition 2.6** (eq. `eq:alternative`, consequence of
Propositions 2.3 and 2.4): for `p ∈ 𝒩*` and `ξ ∈ Q_p^*`,
`H̄_φ(ξ) = ⟨ξ, v_p⟩⟨ξ, w_p⟩/|v_p × w_p|`. -/
def Prop26AlternativeStep : Prop :=
  ∀ φ : PlanarNorm, ∀ p ∈ φ.cornerSet, ∀ ξ ∈ φ.flatDualCone p,
    φ.effHamiltonianE ξ = (φ.cornerTerm p ξ : EReal)

/-- **Step of Proposition 2.6** (Proposition 2.4 (i), as used):
if `H̄_φ(ξ) > 0`, then `ξ ∈ Q_p^*` and `H̄_φ(ξ) = ⟨ξ, v_p⟩⟨ξ, w_p⟩/|v_p × w_p|` for some `p ∈ 𝒩*`. -/
def Prop26AttainedStep : Prop :=
  ∀ φ : PlanarNorm, ∀ ξ : Plane, 0 < φ.effHamiltonianE ξ →
    ∃ p ∈ φ.cornerSet, ξ ∈ φ.flatDualCone p ∧ φ.effHamiltonianE ξ = (φ.cornerTerm p ξ : EReal)

/-- **Proposition 2.6** from its three steps and Proposition 2.5. Finiteness: a value `⊤ > 0` would
be attained by a real term. Lower semicontinuity: the first step. Upper semicontinuity at `ξ₀`, level `y > H̄_φ(ξ₀)`:
near `ξ₀`, `‖ξ‖ ≤ ‖ξ₀‖ + 1 =: R`; if `H̄_φ(ξ) ≥ y` then `H̄_φ(ξ)` is the term of some `p` with `ξ ∈ Q_p^*`, and
`p` lies in the finite set `𝒩*_{R,y}` (Proposition 2.5); near `ξ₀` each such `p` has either `ξ ∉ Q_p^*` (if
`ξ₀ ∉ Q_p^*`, `Q_p^*` being closed) or term `< y` (if `ξ₀ ∈ Q_p^*`, where the term is continuous and equals
`H̄_φ(ξ₀) < y` by `eq:alternative`). -/
theorem prop26_of_steps (hL : Prop26LowerSemicontinuousStep) (hA : Prop26AlternativeStep)
    (hT : Prop26AttainedStep) (h25 : Prop25Stmt) : Prop26ContinuityStmt := by
  intro φ
  have hfin : ∀ ξ, φ.effHamiltonianE ξ ≠ ⊤ := by
    intro ξ hξ
    obtain ⟨p, -, -, hp⟩ := hT φ ξ (by rw [hξ]; exact EReal.zero_lt_top)
    rw [hξ] at hp
    exact EReal.coe_ne_top _ hp.symm
  refine ⟨hfin, ?_⟩
  have hcoe := PlanarNorm.effHamiltonianE_eq_coe hfin
  refine continuous_iff_continuousAt.2 fun ξ₀ =>
    continuousAt_iff_lower_upperSemicontinuousAt.2 ⟨fun y hy => ?_, fun y hy => ?_⟩
  · have : (y : EReal) < φ.effHamiltonianE ξ₀ := by rw [hcoe]; exact EReal.coe_lt_coe_iff.2 hy
    filter_upwards [hL φ ξ₀ y this] with ξ hξ
    rw [hcoe] at hξ
    exact EReal.coe_lt_coe_iff.1 hξ
  · have hy0 : 0 < y := (PlanarNorm.zero_le_effHamiltonian ξ₀).trans_lt hy
    set R := ‖ξ₀‖ + 1 with hRdef
    set F := {p ∈ φ.cornerSet | ∃ ζ ∈ Metric.closedBall (0 : Plane) R,
      y ≤ |cross (φ.flatV p) (φ.flatW p)|⁻¹ * ⟪ζ, φ.flatV p⟫_ℝ * ⟪ζ, φ.flatW p⟫_ℝ} with hFdef
    have hF : F.Finite := h25 φ R y (by positivity) hy0
    have hev : ∀ᶠ ξ in 𝓝 ξ₀, ∀ p ∈ F, ξ ∉ φ.flatDualCone p ∨ φ.cornerTerm p ξ < y := by
      refine (eventually_all_finite hF).2 fun p hp => ?_
      by_cases h₀ : ξ₀ ∈ φ.flatDualCone p
      · have h1 : φ.cornerTerm p ξ₀ < y := by
          have h := hA φ p hp.1 ξ₀ h₀
          rw [hcoe, EReal.coe_eq_coe_iff] at h
          rwa [← h]
        filter_upwards [(PlanarNorm.continuous_cornerTerm p).continuousAt.eventually_lt
          continuousAt_const h1] with ξ hξ
        exact Or.inr hξ
      · filter_upwards [(PlanarNorm.isClosed_flatDualCone p).isOpen_compl.mem_nhds h₀] with ξ hξ
        exact Or.inl hξ
    filter_upwards [hev, Metric.ball_mem_nhds ξ₀ one_pos] with ξ hξ hξb
    by_contra! hge
    obtain ⟨p, hp, hpξ, hpt⟩ :=
      hT φ ξ (by rw [hcoe]; exact EReal.coe_lt_coe_iff.2 (hy0.trans_le hge))
    rw [hcoe, EReal.coe_eq_coe_iff] at hpt
    have hξR : ξ ∈ Metric.closedBall (0 : Plane) R := by
      rw [mem_closedBall_zero_iff]
      rw [Metric.mem_ball, dist_eq_norm] at hξb
      linarith [norm_sub_norm_le ξ ξ₀]
    have hmem : p ∈ F := by
      refine ⟨hp, ξ, hξR, ?_⟩
      have : |cross (φ.flatV p) (φ.flatW p)|⁻¹ * ⟪ξ, φ.flatV p⟫_ℝ * ⟪ξ, φ.flatW p⟫_ℝ =
          φ.cornerTerm p ξ := by unfold PlanarNorm.cornerTerm; ring
      rw [this, ← hpt]; exact hge
    rcases hξ p hmem with h | h
    · exact h hpξ
    · linarith

/-! ### Reduction of the two steps `eq:alternative` and "the supremum is attained" to Propositions 2.3-2.4 -/

lemma perp_neg (x : Plane) : perp (-x) = -perp x := by
  rw [plane_ext_iff]; simp

namespace PlanarNorm

variable {φ : PlanarNorm}

lemma effHamiltonianE_eq_max (ξ : Plane) :
    φ.effHamiltonianE ξ = max (⨆ p ∈ φ.cornerSet, (φ.cornerTerm p ξ : EReal)) 0 := rfl

/-- The term of `-p` is the term of `p` (`w_{-p} = -w_p`, `v_{-p} = -v_p`). -/
lemma cornerTerm_neg (p ξ : Plane) : φ.cornerTerm (-p) ξ = φ.cornerTerm p ξ := by
  obtain ⟨hw, hv⟩ := flatW_neg_and_flatV_neg (φ := φ) p
  unfold cornerTerm
  rw [hw, hv, inner_neg_right, inner_neg_right, cross_neg_left, cross_neg_right, neg_neg, neg_mul_neg]

lemma inner_nonpos_of_mem_flatDualCone {p ξ : Plane} (hξ : ξ ∈ φ.flatDualCone p) :
    ⟪ξ, φ.flatW p⟫_ℝ ≤ 0 ∧ ⟪ξ, φ.flatV p⟫_ℝ ≤ 0 := by
  have h := Set.mem_iInter₂.1 hξ
  exact ⟨h _ ⟨1, 0, zero_le_one, le_rfl, by simp⟩, h _ ⟨0, 1, le_rfl, zero_le_one, by simp⟩⟩

/-- If the term of `p ∈ 𝒩*` is nonnegative and dominates every other term, `H̄_φ(ξ)` equals it. -/
lemma effHamiltonianE_eq_cornerTerm {p ξ : Plane} (hp : p ∈ φ.cornerSet) (h0 : 0 ≤ φ.cornerTerm p ξ)
    (hle : ∀ q ∈ φ.cornerSet, φ.cornerTerm q ξ ≤ φ.cornerTerm p ξ) :
    φ.effHamiltonianE ξ = (φ.cornerTerm p ξ : EReal) := by
  rw [effHamiltonianE_eq_max, le_antisymm (iSup₂_le fun q hq => EReal.coe_le_coe_iff.2 (hle q hq))
    (le_iSup₂_of_le p hp le_rfl)]
  exact max_eq_left (EReal.coe_nonneg.2 h0)

/-- A point of the closed facet cone `𝒬_p` lying in the open cone `int 𝒬_q` forces `p = q`
(`𝒬_p` is convex with nonempty interior, so `𝒬_p ⊆ closure(int 𝒬_p)`, and the `int 𝒬_p` are pairwise disjoint).
-/
lemma eq_of_mem_facetCone_of_mem_interior {p q x : Plane} (hp : p ∈ φ.cornerSet)
    (hx : x ∈ φ.facetCone p) (hxq : x ∈ interior (φ.facetCone q)) : p = q := by
  by_contra hpq
  have hconv : Convex ℝ (φ.facetCone p) := fun y hy z hz a b ha hb _ =>
    add_mem_facetCone hp.1.le (smul_mem_facetCone ha hy) (smul_mem_facetCone hb hz)
  have hcl : x ∈ closure (interior (φ.facetCone p)) := by
    rw [hconv.closure_interior_eq_closure_of_nonempty_interior (interior_facetCone_nonempty hp)]
    exact subset_closure hx
  obtain ⟨y, hyq, hyp⟩ := mem_closure_iff.1 hcl _ isOpen_interior hxq
  exact Set.disjoint_left.1 (disjoint_interior_facetCone hpq) hyp hyq

end PlanarNorm

/-- Part (i) of Proposition 2.4 (`prop:noncoercive`), the only part
of `Prop24NoncoerciveStmt` used in the proof of Proposition 2.6. -/
def Prop24NoncoercivePartOne : Prop :=
  ∀ (φ : PlanarNorm) (ξ : Plane),
    {p ∈ φ.cornerSet | 0 < ⟪ξ, φ.flatV p⟫_ℝ * ⟪ξ, φ.flatW p⟫_ℝ / |cross (φ.flatV p) (φ.flatW p)|}.encard ≤ 2 ∧
    ∀ p ∈ φ.cornerSet, 0 < ⟪ξ, φ.flatV p⟫_ℝ * ⟪ξ, φ.flatW p⟫_ℝ / |cross (φ.flatV p) (φ.flatW p)| →
      perp ξ ∈ interior (φ.facetCone p) ∪ -interior (φ.facetCone p)

theorem prop24NoncoercivePartOne_of_prop24 (h24 : Prop24NoncoerciveStmt) : Prop24NoncoercivePartOne :=
  fun φ ξ => (h24 φ).1 ξ

/-- `Prop26AttainedStep` from Proposition 2.4 (i): the positive terms are at most two, so the
supremum is a maximum, attained at some `p`; the two inner products `⟨ξ, v_p⟩, ⟨ξ, w_p⟩` have the same sign, and
`ξ ∈ Q_p^*` or `ξ ∈ Q_{-p}^*`, the term of `-p ∈ 𝒩*` being that of `p`. -/
theorem prop26AttainedStep_of_prop24 (h24 : Prop24NoncoercivePartOne) : Prop26AttainedStep := by
  intro φ ξ hpos
  set S := {p ∈ φ.cornerSet | 0 < φ.cornerTerm p ξ}
  have hS : S.Finite := Set.finite_of_encard_le_coe (k := 2) (h24 φ ξ).1
  rw [PlanarNorm.effHamiltonianE_eq_max] at hpos
  have hsup : 0 < ⨆ p ∈ φ.cornerSet, (φ.cornerTerm p ξ : EReal) := by
    rcases lt_max_iff.1 hpos with h | h
    · exact h
    · exact absurd h (lt_irrefl 0)
  have hne : S.Nonempty := by
    obtain ⟨p, hp⟩ := lt_iSup_iff.1 hsup
    obtain ⟨hpc, hp'⟩ := lt_iSup_iff.1 hp
    exact ⟨p, hpc, EReal.coe_pos.1 hp'⟩
  obtain ⟨p, hpS, hmax⟩ := Set.exists_max_image S (φ.cornerTerm · ξ) hS hne
  have hval := PlanarNorm.effHamiltonianE_eq_cornerTerm hpS.1 hpS.2.le fun q hq => by
    by_cases hqS : q ∈ S
    · exact hmax q hqS
    · exact (not_lt.1 fun h => hqS ⟨hq, h⟩).trans hpS.2.le
  have hprod : 0 < ⟪ξ, φ.flatV p⟫_ℝ * ⟪ξ, φ.flatW p⟫_ℝ := by
    by_contra h
    have := div_nonpos_of_nonpos_of_nonneg (not_lt.1 h) (abs_nonneg (cross (φ.flatV p) (φ.flatW p)))
    exact absurd hpS.2 (not_lt.2 this)
  rcases pos_and_pos_or_neg_and_neg_of_mul_pos hprod with ⟨hv, hw⟩ | ⟨hv, hw⟩
  · obtain ⟨hw', hv'⟩ := PlanarNorm.flatW_neg_and_flatV_neg (φ := φ) p
    refine ⟨-p, PlanarNorm.neg_mem_cornerSet_iff.2 hpS.1, ?_, by rw [PlanarNorm.cornerTerm_neg]; exact hval⟩
    exact PlanarNorm.mem_flatDualCone_of_inner_nonpos (by rw [hw', inner_neg_right]; linarith)
      (by rw [hv', inner_neg_right]; linarith)
  · exact ⟨p, hpS.1, PlanarNorm.mem_flatDualCone_of_inner_nonpos hw.le hv.le, hval⟩

/-- `Prop26AlternativeStep` (eq. `eq:alternative`) from Propositions 2.3 and 2.4 (i): for
`ξ ∈ Q_p^*`, the term of `p` is `≥ 0`; a term of `q ∈ 𝒩*` exceeding it is positive, so
`ξ^⊥ ∈ int(𝒬_q) ∪ -int(𝒬_q)` (Proposition 2.4 (i)), while `-ξ^⊥ = (-ξ)^⊥ ∈ 𝒬_p` (Proposition 2.3); hence
`q = -p` or `q = p` (`PlanarNorm.eq_of_mem_facetCone_of_mem_interior`, `𝒬_{-p} = -𝒬_p`), and these two terms are
equal. -/
theorem prop26AlternativeStep_of_steps (h23 : Prop23KeyDualityStmt) (h24 : Prop24NoncoercivePartOne) :
    Prop26AlternativeStep := by
  intro φ p hp ξ hξ
  obtain ⟨hξw, hξv⟩ := PlanarNorm.inner_nonpos_of_mem_flatDualCone hξ
  have h0 : 0 ≤ φ.cornerTerm p ξ :=
    div_nonneg (mul_nonneg_of_nonpos_of_nonpos hξv hξw) (abs_nonneg _)
  refine PlanarNorm.effHamiltonianE_eq_cornerTerm hp h0 fun q hq => ?_
  by_contra! hlt
  have hpd : -perp ξ ∈ φ.facetCone p := by
    rw [← perp_neg]; exact ((h23 φ p hp (-ξ)).1).1 (by rwa [neg_neg])
  rcases (h24 φ ξ).2 q hq (h0.trans_lt hlt) with h | h
  · have hpd' : perp ξ ∈ φ.facetCone (-p) := by
      rw [PlanarNorm.facetCone_neg, Set.mem_neg]; exact hpd
    have := PlanarNorm.eq_of_mem_facetCone_of_mem_interior
      (PlanarNorm.neg_mem_cornerSet_iff.2 hp) hpd' h
    rw [← this, PlanarNorm.cornerTerm_neg] at hlt
    exact lt_irrefl _ hlt
  · have := PlanarNorm.eq_of_mem_facetCone_of_mem_interior hp hpd (Set.mem_neg.1 h)
    rw [this] at hlt
    exact lt_irrefl _ hlt

/-- **Proposition 2.6** from Propositions 2.3, 2.4, 2.5 and the lower semicontinuity step. -/
theorem prop26_of_prop23_prop24_prop25 (hL : Prop26LowerSemicontinuousStep) (h23 : Prop23KeyDualityStmt)
    (h24 : Prop24NoncoerciveStmt) (h25 : Prop25Stmt) : Prop26ContinuityStmt :=
  prop26_of_steps hL (prop26AlternativeStep_of_steps h23 (prop24NoncoercivePartOne_of_prop24 h24))
    (prop26AttainedStep_of_prop24 (prop24NoncoercivePartOne_of_prop24 h24)) h25

end ParetoPeeling
