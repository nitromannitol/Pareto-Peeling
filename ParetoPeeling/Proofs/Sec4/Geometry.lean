import ParetoPeeling.Steps.Sec4.Lemma41
import ParetoPeeling.Steps.Sec4.Prop45
import ParetoPeeling.Steps.Sec2.Cor21
import ParetoPeeling.Proofs.Sec2.Duality

/-! # Lemma 4.1 and Proposition 4.5: convex domains are Pareto efficient; polyhedral norms and compatibility

Proofs of the steps of `ParetoPeeling.Steps.Sec4.Lemma41` and `ParetoPeeling.Steps.Sec4.Prop45`, and

* `lemma41 : Thm21DurierStmt → Lemma41ConvexEfficientStmt` — Lemma 4.1 (`lemma:convexity-and-efficient`);
* `prop45 : Thm21DurierStmt → Prop45PolyhedralCompatibleStmt` — Proposition 4.5
  (`prop:polyhedral-compatibility`).

Literature input: Theorem 2.1 (`Thm21DurierStmt`, cited, Durier-Michelot), as an explicit hypothesis.

Departure from the printed proof of Lemma 4.1, no statement changed: the cited inclusion
`𝒫(Ū) ⊆ Ū` (Durier-Michelot [Corollary 4.1]) is replaced by `int(𝒫(Ū)) ⊆ int(conv(Ū)) = int(Ū)`, condition (ii)
of Corollary 2.1 (`cor21_of_thm21`, from Theorem 2.1 and Proposition 2.3); only interiors enter the conclusion.
In Proposition 4.5 the paper concludes `(x₀ + Q_p) ∩ Ū ⊆ ∂Ū`; the proof below gives `⊆ ∂U` directly (what
`𝒞(U, x₀)` requires): a point of `(x₀ + Q_p) ∩ U` would be followed, in the direction `w_p + v_p ∈ int(Q_p)`, by
points of `U ∩ (x₀ + int(Q_p))`.
-/

open scoped Pointwise

namespace ParetoPeeling

/-! ### Lemma 4.1 -/

/-- **Interior of the closure** (`Lemma41InteriorClosureStep`): an open convex `U` satisfies
`int(Ū) = U` (Mathlib's `Convex.interior_closure_eq_interior_of_nonempty_interior`; trivial if `U = ∅`). -/
theorem lemma41InteriorClosureStep : Lemma41InteriorClosureStep := by
  intro U hU hc
  rcases U.eq_empty_or_nonempty with rfl | hne
  · simp
  · rw [hc.interior_closure_eq_interior_of_nonempty_interior (by rwa [hU.interior_eq]), hU.interior_eq]

/-- `Lemma41InteriorHullStep` from Corollary 2.1 (`Cor21Stmt`), condition (ii): for `C` compact convex,
`x ∈ int(𝒫(C)) ⟹ x ∈ int(conv(C)) = int(C)`. -/
theorem lemma41InteriorHullStep_of_cor21 (h21 : Cor21Stmt) : Lemma41InteriorHullStep := by
  intro φ C hC hconv x hx
  have h := ((h21 φ C hC x).mp hx).2
  rwa [hconv.convexHull_eq] at h

/-- **Lemma 4.1** (`lemma:convexity-and-efficient`): an open,
bounded, convex `U ⊆ ℝ²` is Pareto efficient, for every norm `φ`; from Theorem 2.1 (`Thm21DurierStmt`, cited,
Durier-Michelot) through Corollary 2.1 (`cor21_of_thm21`, with Proposition 2.3 `prop23`). -/
theorem lemma41 (hdur : Thm21DurierStmt) : Lemma41ConvexEfficientStmt :=
  lemma41_of_steps (lemma41InteriorHullStep_of_cor21 (cor21_of_thm21 hdur prop23)) lemma41InteriorClosureStep

/-! ### Proposition 4.5 -/

/-- `Prop45ConeStep` from Theorem 2.1: `x₀ ∈ ∂U` and `U` open give `x₀ ∉ U = int(𝒫(Ū))`; the
polyhedral case of Theorem 2.1 for the compact set `Ū` then gives a `p ∈ 𝒩*` with `Ū ∩ (x₀ + int(Q_p)) = ∅`. -/
theorem prop45ConeStep_of_thm21 (hdur : Thm21DurierStmt) : Prop45ConeStep := by
  intro φ U hpoly hb hU hpe x₀ hx₀
  have hx₀U : x₀ ∉ U := by
    rw [hU.frontier_eq] at hx₀
    exact hx₀.2
  have hnot : x₀ ∉ interior (paretoHull φ (closure U)) := by
    rw [hpe]
    exact hx₀U
  rw [(hdur φ (closure U) hb.isCompact_closure).2 hpoly x₀] at hnot
  push Not at hnot
  exact hnot

/-- An open subset of `int(Q_p)`, for `p ∈ 𝒩*`: `{x | v_p × x < 0, w_p × x > 0} ⊆ int(Q_p)`
(by `Q_p = {x | v_p × x ≤ 0, w_p × x ≥ 0}`, `PlanarNorm.flatCone_eq_setOf_cross`). -/
lemma setOf_cross_lt_subset_interior_flatCone (φ : PlanarNorm) {p : Plane} (hp : p ∈ φ.cornerSet) :
    {x | cross (φ.flatV p) x < 0 ∧ 0 < cross (φ.flatW p) x} ⊆ interior (φ.flatCone p) := by
  refine interior_maximal (fun x hx => ?_) ?_
  · rw [φ.flatCone_eq_setOf_cross hp]
    exact ⟨hx.1.le, hx.2.le⟩
  · exact (isOpen_lt (continuous_cross_right _) continuous_const).inter
      (isOpen_lt continuous_const (continuous_cross_right _))

/-- For `p ∈ 𝒩*`, `Q_p + t (w_p + v_p) ⊆ int(Q_p)` for every `t > 0`. -/
lemma add_smul_mem_interior_flatCone (φ : PlanarNorm) {p : Plane} (hp : p ∈ φ.cornerSet) {y : Plane}
    (hy : y ∈ φ.flatCone p) {t : ℝ} (ht : 0 < t) :
    y + t • (φ.flatW p + φ.flatV p) ∈ interior (φ.flatCone p) := by
  have hpos : 0 < cross (φ.flatW p) (φ.flatV p) := (φ.isFlatConeBasis_flatW_flatV hp).2.2.1
  rw [φ.flatCone_eq_setOf_cross hp] at hy
  apply setOf_cross_lt_subset_interior_flatCone φ hp
  set w := φ.flatW p
  set v := φ.flatV p
  have e1 : cross v (y + t • (w + v)) = cross v y - t * cross w v := by
    simp only [cross, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have e2 : cross w (y + t • (w + v)) = cross w y + t * cross w v := by
    simp only [cross, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  refine ⟨?_, ?_⟩
  · rw [e1]; nlinarith [hy.1, mul_pos ht hpos]
  · rw [e2]; nlinarith [hy.2, mul_pos ht hpos]

/-- **Supporting cone** (`Prop45SupportStep`): for `U` open, `x₀ ∈ ∂U`, `p ∈ 𝒩*` and
`Ū ∩ (x₀ + int(Q_p)) = ∅`, the flat cone `Q_p` supports `U` at `x₀`. If `z ∈ (x₀ + Q_p) ∩ Ū` were in `U`,
then `z + t (w_p + v_p) ∈ U ∩ (x₀ + int(Q_p))` for small `t > 0` (`U` open). -/
theorem prop45SupportStep : Prop45SupportStep := by
  intro φ U hU x₀ hx₀ p hp hempty
  have hQ := isConvexCone_flatCone φ p
  refine ⟨hQ, ⟨⟨0, hQ.2.1, by simp⟩, frontier_subset_closure hx₀⟩, ?_⟩
  rintro z ⟨hzQ, hzU⟩
  rw [hU.frontier_eq]
  refine ⟨hzU, fun hz => ?_⟩
  set d := φ.flatW p + φ.flatV p
  have hlim : Filter.Tendsto (fun t : ℝ => z + t • d) (nhds 0) (nhds z) := by
    have hc : Continuous fun t : ℝ => z + t • d :=
      continuous_const.add (continuous_id.smul continuous_const)
    have := hc.tendsto 0
    rwa [zero_smul, add_zero] at this
  obtain ⟨t, htU, htpos⟩ := (((hlim.eventually (hU.mem_nhds hz)).filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), t ∈ Set.Ioi 0)).exists
  have hmem : z + t • d ∈ x₀ +ᵥ interior (φ.flatCone p) := by
    rw [mem_vadd_set_iff_sub_mem]
    have e : z + t • d - x₀ = (z - x₀) + t • d := by abel
    rw [e]
    exact add_smul_mem_interior_flatCone φ hp (mem_vadd_set_iff_sub_mem.mp hzQ) htpos
  exact (Set.eq_empty_iff_forall_notMem.mp hempty) _ ⟨subset_closure htU, hmem⟩

/-- **Proposition 4.5** (`prop:polyhedral-compatibility`): if `φ` is
polyhedral, every bounded, open, Pareto efficient `U ⊆ ℝ²` is compatible with `φ`; from Theorem 2.1
(`Thm21DurierStmt`, cited, Durier-Michelot). -/
theorem prop45 (hdur : Thm21DurierStmt) : Prop45PolyhedralCompatibleStmt :=
  prop45_of_steps (prop45ConeStep_of_thm21 hdur) prop45SupportStep

end ParetoPeeling
