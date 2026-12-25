import ParetoPeeling.Statements.Section7
import ParetoPeeling.Statements.Section2
import ParetoPeeling.Infra.ParetoHull
import ParetoPeeling.Proofs.Sec7.SpecialPareto

/-! # Steps of the proof of Lemma 7.7 (special planar growth)

Division into steps of the proof of Lemma 7.7 (`lemma:special-planar-growth`,
proof sketched, "similar in spirit to that of Lemma 7.5").

**The frame.** For `q' ≠ 0` write `σ(z) = ‖q'‖⁻¹ ⟨z, q'⟩` and `τ(z) = ‖q'^⊥‖⁻¹ ⟨z, q'^⊥⟩` (`frameS`, `frameT`),
the coordinates in the orthonormal frame `(q'/‖q'‖, q'^⊥/‖q'^⊥‖)`. Then
`D^{q'}_-[a, b] = {-a ≤ τ ≤ 0, |σ| ≤ b}` and `int(Q_{±,-}(q')) ⊇ {±σ > 0, τ < 0}`.

**The cells** (the rotated and rescaled grid of Lemma 7.5: "all that is different is `[0, ∞)²` is replaced
by `Q_{-,+}(q')`; the geometrical picture differs only by a rotation"): for steps `α, β > 0` and a level `ℓ ∈ ℕ`, the
two cells `specialGrowthCell q' x₀ α β ℓ c` (`c : Fin 2`, sign `+` for `c = 0`, `-` for `c = 1`) are the closed
rectangles `±σ(z - x₀) ∈ [(ℓ+1) α, (ℓ+1) α + α/2]`, `-τ(z - x₀) ∈ [(ℓ+1) β, (ℓ+1) β + β/2]`. A level is good if
both its cells meet `A` (the paper's chain `x_{2i-1}, x_{2i}`). `specialGrowth_chain` is the induction of the proof
(eq. `eq:pre-iterate`, iterated): Proposition 7.3, in the base-point form
`PlanarNorm.IsSpecialParetoChoice.mem_interior_paretoHull`, and the dynamic programming principle (Proposition 2.1
with Theorem 2.1, `le_height_of_mem_interior_paretoHull`) give
`u_A(x₀) ≥ min(u_A(x^{+,+}), u_A(x^{-,+}), s + #{good levels})`.

**The scales.** With `t = f(x₀)`, `L(t) = √(24/t)`, `h_n = L(t) n^{-1/2}`, the steps are
`α_n = h_n √(b/a)`, `β_n = h_n √(a/b)` (the transformation `T` of Lemma 7.5, `det T = 1`) and there are
`m_n = ⌊√(ab)/h_n⌋ - 1` levels, so `(m_n + 1) α_n ≤ b`, `(m_n + 1) β_n ≤ a`: all cells lie in `x₀ + D^{q'}_-[a, b]`.
Each cell has area `h_n²/4 = 6/(t n)`, so mean `≥ n (t/2) · 6/(t n) = 3` under the intensity `nf` where `f > t/2`.

**Deviation from the printed proof** (as for Lemma 7.4): the strong law of large numbers for
a triangular array is replaced by Hoeffding's inequality for the `2 m_n` independent indicators of empty cells and the
Borel-Cantelli lemma over the countable family `(q', x₀, a, b) ∈ 𝒟 × ℚ² × ℚ²` (`Lemma77CellCountStep`). Proposition
7.2 is not needed: only the void probability `P(X ∩ C = ∅) = e^{-μ(C)}` is used.

**Strengthening used by Lemma 7.6.** The proof of Lemma 7.6 applies Lemma 7.7 at the rational
centres `x^{±,-}_ν` and needs `ρ(f(x^{±,-}_ν))` to be bounded below by a positive function of `f(x₀)`; the printed
Lemma 7.7 gives no regularity of `ρ`. The function `ρ(t) = 1/(8 √2 L(t))` built here is monotone
(`Lemma77MonotoneStmt`), which suffices.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped InnerProductSpace Pointwise ENNReal

namespace ParetoPeeling

universe u

/-! ### The frame of `q'` -/

/-- The coordinate `σ(z) = ‖q‖⁻¹ ⟨z, q⟩` of `z` along `q / ‖q‖` (the coordinate bounded by `b` in
`D^q_-[a, b]`). -/
noncomputable def frameS (q z : Plane) : ℝ := ‖q‖⁻¹ * ⟪z, q⟫_ℝ

/-- The coordinate `τ(z) = ‖q^⊥‖⁻¹ ⟨z, q^⊥⟩` of `z` along `q^⊥ / ‖q^⊥‖` (the coordinate in `[-a, 0]` in
`D^q_-[a, b]`). -/
noncomputable def frameT (q z : Plane) : ℝ := ‖perp q‖⁻¹ * ⟪z, perp q⟫_ℝ

lemma mem_lowerRect_iff {q v : Plane} {a b : ℝ} :
    v ∈ lowerRect q a b ↔ -a ≤ frameT q v ∧ frameT q v ≤ 0 ∧ |frameS q v| ≤ b := by
  simp only [lowerRect, frameT, frameS, Set.mem_setOf_eq, abs_mul, abs_inv, abs_norm]

lemma self_mem_vadd_lowerRect (q x₀ : Plane) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    x₀ ∈ x₀ +ᵥ lowerRect q a b := by
  rw [mem_vadd_set_iff_sub_mem, sub_self, mem_lowerRect_iff]
  have h0T : frameT q 0 = 0 := by simp [frameT]
  have h0S : frameS q 0 = 0 := by simp [frameS]
  rw [h0T, h0S, abs_zero]
  exact ⟨by linarith, le_rfl, hb⟩

lemma frameS_sub (q z w : Plane) : frameS q (z - w) = frameS q z - frameS q w := by
  simp only [frameS, inner_sub_left]; ring

lemma frameT_sub (q z w : Plane) : frameT q (z - w) = frameT q z - frameT q w := by
  simp only [frameT, inner_sub_left]; ring

lemma norm_perp' (q : Plane) : ‖perp q‖ = ‖q‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  simp [perp, pt, Fin.sum_univ_two, add_comm]

lemma perp_ne_zero' {q : Plane} (hq : q ≠ 0) : perp q ≠ 0 := by
  intro h
  apply hq
  rw [← norm_eq_zero, ← norm_perp', h, norm_zero]

lemma inner_neg_of_frameS_neg {q z : Plane} (h : frameS q z < 0) : ⟪z, q⟫_ℝ < 0 := by
  unfold frameS at h
  by_contra h'
  exact absurd h (not_lt.2 (mul_nonneg (inv_nonneg.2 (norm_nonneg _)) (not_lt.1 h')))

lemma inner_pos_of_frameS_pos {q z : Plane} (h : 0 < frameS q z) : 0 < ⟪z, q⟫_ℝ := by
  unfold frameS at h
  by_contra h'
  exact absurd h (not_lt.2 (mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 (norm_nonneg _)) (not_lt.1 h')))

lemma inner_perp_neg_of_frameT_neg {q z : Plane} (h : frameT q z < 0) : ⟪z, perp q⟫_ℝ < 0 := by
  unfold frameT at h
  by_contra h'
  exact absurd h (not_lt.2 (mul_nonneg (inv_nonneg.2 (norm_nonneg _)) (not_lt.1 h')))

lemma mem_interior_quadrantMinusMinus_of_lt {q v : Plane} (h1 : ⟪v, q⟫_ℝ < 0) (h2 : ⟪v, perp q⟫_ℝ < 0) :
    v ∈ interior (quadrantMinusMinus q) := by
  have hopen : IsOpen ({w : Plane | ⟪w, q⟫_ℝ < 0} ∩ {w | ⟪w, perp q⟫_ℝ < 0}) :=
    (isOpen_lt (continuous_id.inner continuous_const) continuous_const).inter
      (isOpen_lt (continuous_id.inner continuous_const) continuous_const)
  refine interior_maximal ?_ hopen (Set.mem_inter h1 h2)
  intro w hw
  exact ⟨le_of_lt hw.1, le_of_lt hw.2⟩

lemma mem_interior_quadrantPlusMinus_of_lt {q v : Plane} (h1 : 0 < ⟪v, q⟫_ℝ) (h2 : ⟪v, perp q⟫_ℝ < 0) :
    v ∈ interior (quadrantPlusMinus q) := by
  have hopen : IsOpen ({w : Plane | 0 < ⟪w, q⟫_ℝ} ∩ {w | ⟪w, perp q⟫_ℝ < 0}) :=
    (isOpen_lt continuous_const (continuous_id.inner continuous_const)).inter
      (isOpen_lt (continuous_id.inner continuous_const) continuous_const)
  refine interior_maximal ?_ hopen (Set.mem_inter h1 h2)
  intro w hw
  exact ⟨le_of_lt hw.1, le_of_lt hw.2⟩

/-! ### The dynamic programming principle on a Pareto hull -/

/-- **Dynamic programming on a Pareto hull** (Proposition 2.1 with Theorem 2.1; the step "in terms of the height
function, reads"): for `A` finite and `S` finite, if `x ∈ int(𝒫(S))` and every `y ∈ S` has
`u_A(y) + 1_A(y) ≥ k`, then `u_A(x) ≥ k`. -/
theorem le_height_of_mem_interior_paretoHull (hdur : Thm21DurierStmt) (hdpp : Prop21DPPStmt) {φ : PlanarNorm}
    {A S : Set Plane} (hA : A.Finite) (hS : S.Finite) {x : Plane} (hx : x ∈ interior (paretoHull φ S))
    {k : ℕ∞} (hk : ∀ y ∈ S, k ≤ height φ A y + A.indicator (fun _ => (1 : ℕ∞)) y) :
    k ≤ height φ A x := by
  obtain ⟨hcone, hhalf⟩ := ((hdur φ S hS.isCompact).1 x).1 hx
  rw [(hdpp φ A hA).1 x]
  refine le_min (le_iInf₂ fun p hp => ?_) (le_iInf₂ fun q hq => ?_)
  · obtain ⟨y, hyS, hy⟩ := Set.nonempty_iff_ne_empty.2 (hcone p hp)
    exact le_iSup₂_of_le y hy (hk y hyS)
  · obtain ⟨y, hyS, hy⟩ := Set.nonempty_iff_ne_empty.2 (hhalf q hq)
    exact le_iSup₂_of_le y hy (hk y hyS)

/-! ### The cells and the chain -/

/-- The sign `+1` (`c = 0`) or `-1` (`c = 1`) of the two cells of a level. -/
def cellSign (c : Fin 2) : ℝ := ![1, -1] c

lemma cellSign_eq (c : Fin 2) : cellSign c = 1 ∨ cellSign c = -1 := by
  fin_cases c <;> simp [cellSign]

/-- The cell of level `ℓ` and sign `cellSign c` around `x₀` in the frame of `q`, for the steps `α, β` (the rotated
cells of the proof of Lemma 7.7): the closed rectangle
`cellSign c · σ(z - x₀) ∈ [(ℓ+1) α, (ℓ+1) α + α/2]`, `-τ(z - x₀) ∈ [(ℓ+1) β, (ℓ+1) β + β/2]`. -/
def specialGrowthCell (q x₀ : Plane) (α β : ℝ) (ℓ : ℕ) (c : Fin 2) : Set Plane :=
  {z | ((ℓ : ℝ) + 1) * α ≤ cellSign c * frameS q (z - x₀) ∧
    cellSign c * frameS q (z - x₀) ≤ ((ℓ : ℝ) + 1) * α + α / 2 ∧
    ((ℓ : ℝ) + 1) * β ≤ -frameT q (z - x₀) ∧ -frameT q (z - x₀) ≤ ((ℓ : ℝ) + 1) * β + β / 2}

open Classical in
/-- The good levels `ℓ < m`: both cells of level `ℓ` meet `A` (the levels carrying a pair `x_{2i-1}, x_{2i}` of the
chain of the proof of Lemma 7.7). -/
noncomputable def specialGrowthGoodLevels (A : Set Plane) (q x₀ : Plane) (α β : ℝ) (m : ℕ) : Finset ℕ :=
  (Finset.range m).filter fun ℓ => ∀ c : Fin 2, (A ∩ specialGrowthCell q x₀ α β ℓ c).Nonempty

lemma specialGrowthCell_subset_lowerRect {q x₀ : Plane} {α β a b : ℝ} (hα : 0 < α) (hβ : 0 < β) {m ℓ : ℕ}
    (hℓ : ℓ < m) (ha : ((m : ℝ) + 1) * β ≤ a) (hb : ((m : ℝ) + 1) * α ≤ b) (c : Fin 2) :
    specialGrowthCell q x₀ α β ℓ c ⊆ x₀ +ᵥ lowerRect q a b := by
  intro z hz
  obtain ⟨h1, h2, h3, h4⟩ := hz
  rw [mem_vadd_set_iff_sub_mem, mem_lowerRect_iff]
  have hℓm : (ℓ : ℝ) + 1 ≤ m := by exact_mod_cast hℓ
  refine ⟨by nlinarith, by nlinarith, ?_⟩
  rcases cellSign_eq c with hc | hc <;> rw [hc] at h1 h2
  · rw [abs_le]; constructor <;> nlinarith
  · rw [abs_le]; constructor <;> nlinarith

/-- **The chain of the proof of Lemma 7.7** (eq. `eq:pre-iterate` iterated): for `A` finite, if
`x^{±,+} - z ∈ A_{ζ(q)}(q) ∩ int(Q_{±,+}(q'))` for every `z ∈ D`, every cell of a level `< m` lies in `D`, `x₀ ∈ D`
and `K ≤ u_A` on `D`, then `u_A(x₀) ≥ min(u_A(x^{+,+}), u_A(x^{-,+}), K + #{good levels < m})`. -/
theorem specialGrowth_chain (hdur : Thm21DurierStmt) (hdpp : Prop21DPPStmt) {φ : PlanarNorm} {ζ R : Plane → ℝ}
    (hspec : φ.IsSpecialParetoChoice ζ R) {q q' : Plane} (hq : q ∈ φ.offFacetExtremeSet)
    (hq' : q' ∈ Metric.closedBall q (R q) ∩ φ.offFacetExtremeSet) {A : Set Plane} (hA : A.Finite)
    {x₀ xPP xMP : Plane} {D : Set Plane}
    (hPP : ∀ z ∈ D, xPP - z ∈ conicNbhd (ζ q) q ∩ interior (quadrantPlusPlus q'))
    (hMP : ∀ z ∈ D, xMP - z ∈ conicNbhd (ζ q) q ∩ interior (quadrantMinusPlus q'))
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (m : ℕ)
    (hcell : ∀ ℓ < m, ∀ c : Fin 2, specialGrowthCell q' x₀ α β ℓ c ⊆ D) (hx₀ : x₀ ∈ D)
    (K : ℕ∞) (hK : ∀ z ∈ D, K ≤ height φ A z) :
    min (min (height φ A xPP) (height φ A xMP)) (K + (specialGrowthGoodLevels A q' x₀ α β m).card) ≤
      height φ A x₀ := by
  classical
  set M := min (height φ A xPP) (height φ A xMP) with hM
  set G := specialGrowthGoodLevels A q' x₀ α β m with hG
  -- the region `R_k` above level `k`
  let Rk : ℕ → Set Plane := fun k =>
    {z | |frameS q' (z - x₀)| < ((k : ℝ) + 1) * α ∧ -(((k : ℝ) + 1) * β) < frameT q' (z - x₀)}
  have hRk_mono : ∀ k z, z ∈ Rk k → z ∈ Rk (k + 1) := by
    intro k z ⟨h1, h2⟩
    simp only [Rk, Set.mem_setOf_eq, Nat.cast_add, Nat.cast_one]
    constructor <;> nlinarith
  have hcell_R : ∀ k (c : Fin 2) z, z ∈ specialGrowthCell q' x₀ α β k c → z ∈ Rk (k + 1) := by
    intro k c z ⟨h1, h2, h3, h4⟩
    simp only [Rk, Set.mem_setOf_eq, Nat.cast_add, Nat.cast_one]
    refine ⟨?_, by nlinarith⟩
    rcases cellSign_eq c with hc | hc <;> rw [hc] at h1 h2 <;> rw [abs_lt] <;> constructor <;> nlinarith
  have key : ∀ d k : ℕ, k + d = m → ∀ z ∈ D, z ∈ Rk k → min M (K + (G.filter (k ≤ ·)).card) ≤ height φ A z := by
    intro d
    induction d with
    | zero =>
      intro k hk z hzD _
      have hempty : G.filter (k ≤ ·) = ∅ := by
        ext ℓ
        simp only [hG, specialGrowthGoodLevels, Finset.mem_filter, Finset.mem_range, Finset.notMem_empty,
          iff_false]
        rintro ⟨⟨h1, _⟩, h2⟩
        omega
      rw [hempty, Finset.card_empty, Nat.cast_zero, add_zero]
      exact (min_le_right _ _).trans (hK z hzD)
    | succ d ih =>
      intro k hk z hzD hzR
      have hkm : k < m := by omega
      by_cases hkG : k ∈ G
      · have hfilt : G.filter (k ≤ ·) = insert k (G.filter (k + 1 ≤ ·)) := by
          ext ℓ
          simp only [Finset.mem_filter, Finset.mem_insert]
          constructor
          · rintro ⟨hℓ, hkℓ⟩
            rcases Nat.eq_or_lt_of_le hkℓ with h | h
            · exact Or.inl h.symm
            · exact Or.inr ⟨hℓ, h⟩
          · rintro (h | ⟨hℓ, h⟩)
            · exact ⟨h ▸ hkG, h.ge⟩
            · exact ⟨hℓ, by omega⟩
        have hnot : k ∉ G.filter (k + 1 ≤ ·) := by simp
        rw [hfilt, Finset.card_insert_of_notMem hnot]
        have hgood := (Finset.mem_filter.1 (hG ▸ hkG)).2
        obtain ⟨wp, hwpA, hwp⟩ := hgood 0
        obtain ⟨wm, hwmA, hwm⟩ := hgood 1
        have IH : ∀ w ∈ D, w ∈ Rk (k + 1) →
            min M (K + (G.filter (k + 1 ≤ ·)).card) ≤ height φ A w :=
          fun w hwD hwR => ih (k + 1) (by omega) w hwD hwR
        have hwpD := hcell k hkm 0 hwp
        have hwmD := hcell k hkm 1 hwm
        have Hp := IH wp hwpD (hcell_R k 0 wp hwp)
        have Hm := IH wm hwmD (hcell_R k 1 wm hwm)
        -- the cone conditions at `z`
        obtain ⟨hz1, hz2⟩ := hzR
        obtain ⟨p1, -, p3, -⟩ := hwp
        obtain ⟨m1, -, m3, -⟩ := hwm
        simp only [cellSign, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
          one_mul, neg_one_mul] at p1 m1
        rw [abs_lt] at hz1
        have hPMz : wp - z ∈ interior (quadrantPlusMinus q') := by
          have e1 : frameS q' (wp - z) = frameS q' (wp - x₀) - frameS q' (z - x₀) := by
            rw [← frameS_sub]; congr 1; abel
          have e2 : frameT q' (wp - z) = frameT q' (wp - x₀) - frameT q' (z - x₀) := by
            rw [← frameT_sub]; congr 1; abel
          refine mem_interior_quadrantPlusMinus_of_lt (inner_pos_of_frameS_pos ?_)
            (inner_perp_neg_of_frameT_neg ?_)
          · rw [e1]; nlinarith
          · rw [e2]; nlinarith
        have hMMz : wm - z ∈ interior (quadrantMinusMinus q') := by
          have e1 : frameS q' (wm - z) = frameS q' (wm - x₀) - frameS q' (z - x₀) := by
            rw [← frameS_sub]; congr 1; abel
          have e2 : frameT q' (wm - z) = frameT q' (wm - x₀) - frameT q' (z - x₀) := by
            rw [← frameT_sub]; congr 1; abel
          refine mem_interior_quadrantMinusMinus_of_lt (inner_neg_of_frameS_neg ?_)
            (inner_perp_neg_of_frameT_neg ?_)
          · rw [e1]; nlinarith
          · rw [e2]; nlinarith
        have hhull := hspec.mem_interior_paretoHull hq hq' (hPP z hzD) (hMP z hzD) hPMz hMMz
        refine le_height_of_mem_interior_paretoHull hdur hdpp hA (by simp) hhull ?_
        set c := (G.filter (k + 1 ≤ ·)).card
        have hstep : min M (K + ↑(c + 1)) ≤ min M (K + c) + 1 := by
          rw [Nat.cast_add, Nat.cast_one, ← add_assoc]
          rcases le_total M (K + c) with h | h
          · rw [min_eq_left h]
            exact (min_le_left _ _).trans le_self_add
          · rw [min_eq_right h]
            exact min_le_right _ _
        intro y hy
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
        rcases hy with rfl | rfl | rfl | rfl
        · exact (min_le_left _ _).trans ((min_le_left _ _).trans le_self_add)
        · exact (min_le_left _ _).trans ((min_le_right _ _).trans le_self_add)
        · rw [Set.indicator_of_mem hwpA]; exact hstep.trans (add_le_add Hp le_rfl)
        · rw [Set.indicator_of_mem hwmA]; exact hstep.trans (add_le_add Hm le_rfl)
      · have hfilt : G.filter (k ≤ ·) = G.filter (k + 1 ≤ ·) := by
          ext ℓ
          simp only [Finset.mem_filter]
          constructor
          · rintro ⟨hℓ, hkℓ⟩
            refine ⟨hℓ, ?_⟩
            rcases Nat.eq_or_lt_of_le hkℓ with h | h
            · exact absurd (h ▸ hℓ) hkG
            · exact h
          · rintro ⟨hℓ, h⟩
            exact ⟨hℓ, by omega⟩
        rw [hfilt]
        exact ih (k + 1) (by omega) z hzD (hRk_mono k z hzR)
  have h0 := key m 0 (by omega) x₀ hx₀ (by
    simp only [Rk, Set.mem_setOf_eq, sub_self, frameS, frameT, inner_zero_left, mul_zero, abs_zero,
      CharP.cast_eq_zero, zero_add, one_mul]
    exact ⟨hα, by linarith⟩)
  have hfilt0 : G.filter (0 ≤ ·) = G := Finset.filter_true_of_mem fun ℓ _ => Nat.zero_le ℓ
  rwa [hfilt0] at h0

/-! ### The scales and the counting step -/

/-- The scale `L(t) = √(24/t)`: a cell of area `h_n²/4 = L(t)²/(4n)` has mean `≥ n (t/2) L(t)²/(4n) = 3` under the
intensity `nf` where `f > t/2`. -/
noncomputable def specialGrowthScale (t : ℝ) : ℝ := Real.sqrt (24 / t)

/-- The mesh `h_n = L(t) n^{-1/2}` (the side `n^{-1/2}` of the grid of Lemma 7.5 after the transformation `T`,
rescaled by `L(t)`; `n = 0` gives `h_0 = 0`, never used). -/
noncomputable def specialGrowthSide (t : ℝ) (n : ℕ) : ℝ := specialGrowthScale t / Real.sqrt n

/-- The step `α_n = h_n √(b/a)` along `q'/‖q'‖` (the preimage under `T` of the mesh). -/
noncomputable def specialGrowthStepS (a b t : ℝ) (n : ℕ) : ℝ := specialGrowthSide t n * Real.sqrt (b / a)

/-- The step `β_n = h_n √(a/b)` along `q'^⊥/‖q'^⊥‖` (the preimage under `T` of the mesh). -/
noncomputable def specialGrowthStepT (a b t : ℝ) (n : ℕ) : ℝ := specialGrowthSide t n * Real.sqrt (a / b)

/-- The number of levels `m_n = ⌊√(ab)/h_n⌋ - 1` (the paper's `m = ⌈d √n⌉`, `d = √(ab)`), chosen so
that `(m_n + 1) α_n ≤ b` and `(m_n + 1) β_n ≤ a`: all cells lie in `x₀ + D^{q'}_-[a, b]`. -/
noncomputable def specialGrowthDepth (a b t : ℝ) (n : ℕ) : ℕ :=
  ⌊Real.sqrt (a * b) / specialGrowthSide t n⌋₊ - 1

/-- **Counting step of the proof of Lemma 7.7** ("as in that lemma [Lemma 7.5], on an event of
probability one, for all `n` large enough, there is a random integer `L(n) ≥ ρ(f(x₀)) √(2abn)`"; with the repair of
the strong law of large numbers by Hoeffding's inequality and the Borel-Cantelli lemma, valid for every coupling of
the `X_{nf}`): for a countable set `𝒟` of nonzero vectors, on an event of probability one, for every `q' ∈ 𝒟`,
`x₀ ∈ ℚ²` and `a, b ∈ ℚ ∩ (0, ∞)` with `x₀ + D^{q'}_-[a, b] ⊆ {f > f(x₀)/2}`, for all `n` large at least a
quarter of the `m_n` levels are good. -/
def Lemma77CellCountStep : Prop :=
  ∀ 𝒟 : Set Plane, 𝒟.Countable → (∀ q ∈ 𝒟, q ≠ 0) →
  ∀ (U : Set Plane) (f : Plane → ℝ), IsOpen U → Bornology.IsBounded U → IsAdmissibleDensity U f →
  ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → Set Plane),
    (∀ n : ℕ, IsPoissonPointProcess P (X n) (poissonIntensity U fun x => (n : ℝ) * f x)) →
    ∀ᵐ ω ∂P, ∀ q ∈ 𝒟, ∀ x₀ ∈ rationalPoints, ∀ a b : ℚ, 0 < a → 0 < b →
      x₀ +ᵥ lowerRect q a b ⊆ {x | x ∈ U ∧ f x₀ / 2 < f x} →
      ∀ᶠ n : ℕ in atTop, (specialGrowthDepth a b (f x₀) n : ℝ) ≤
        4 * ((specialGrowthGoodLevels (X n ω) q x₀ (specialGrowthStepS a b (f x₀) n)
          (specialGrowthStepT a b (f x₀) n) (specialGrowthDepth a b (f x₀) n)).card : ℝ)

/-- **Lemma 7.7 with a monotone `ρ`** (not printed; it strengthens `Lemma77SpecialPlanarGrowthStmt` by
`MonotoneOn ρ (0, ∞)`). The proof of Lemma 7.6 applies Lemma 7.7
at rational centres `x^{±,-}_ν → x₀` and writes the gain as `ρ(f(x₀))`; Lemma 7.7 gives `ρ(f(x^{±,-}_ν))`, and for an
arbitrary positive `ρ` this need not stay bounded below as `ν → 0`. With `ρ` monotone and `f(x^{±,-}_ν) > f(x₀)/2`,
the gain is at least `ρ(f(x₀)/2)`. The proof of Lemma 7.7 gives a monotone `ρ` (`lemma77_of_steps`). -/
def Lemma77MonotoneStmt : Prop :=
  ∀ φ : PlanarNorm, ∀ ζ R : Plane → ℝ, (∀ q ∈ φ.offFacetExtremeSet, 0 < ζ q ∧ 0 < R q) →
    φ.IsSpecialParetoChoice ζ R →
    ∀ 𝒟 : Set Plane, 𝒟 ⊆ φ.offFacetExtremeSet → 𝒟.Countable → φ.offFacetExtremeSet ⊆ closure 𝒟 →
    ∃ ρ : ℝ → ℝ, (∀ t : ℝ, 0 < t → 0 < ρ t) ∧ MonotoneOn ρ (Set.Ioi 0) ∧
      ∀ (U : Set Plane) (f : Plane → ℝ), IsOpen U → Bornology.IsBounded U → IsAdmissibleDensity U f →
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (X : ℕ → Ω → Set Plane),
        (∀ n : ℕ, IsPoissonPointProcess P (X n) (poissonIntensity U fun x => (n : ℝ) * f x)) →
        ∀ᵐ ω ∂P, ∀ q ∈ φ.offFacetExtremeSet, ∀ q' ∈ 𝒟, ∀ x₀ ∈ rationalPoints, ∀ a b : ℚ, 0 < a → 0 < b →
          x₀ +ᵥ lowerRect q' a b ⊆ {x | x ∈ U ∧ f x₀ / 2 < f x} → q' ∈ Metric.closedBall q (R q) →
          ∀ xPP xMP : Plane,
            x₀ +ᵥ lowerRect q' a b ⊆ xMP +ᵥ -(conicNbhd (ζ q) q ∩ interior (quadrantMinusPlus q')) →
            x₀ +ᵥ lowerRect q' a b ⊆ xPP +ᵥ -(conicNbhd (ζ q) q ∩ interior (quadrantPlusPlus q')) →
            ∀ᶠ n : ℕ in atTop,
              min (min (heightReal φ (X n ω) xPP) (heightReal φ (X n ω) xMP))
                  (sInf (heightReal φ (X n ω) '' (x₀ +ᵥ lowerRect q' a b)) +
                    ρ (f x₀) * Real.sqrt (2 * a * b * n)) ≤
                heightReal φ (X n ω) x₀

/-- The monotone form gives the printed Lemma 7.7. -/
theorem lemma77_of_monotone (h : Lemma77MonotoneStmt.{u}) : Lemma77SpecialPlanarGrowthStmt.{u} := by
  intro φ ζ R hζR hspec 𝒟 h𝒟 h𝒟c h𝒟d
  obtain ⟨ρ, hρ, -, hmain⟩ := h φ ζ R hζR hspec 𝒟 h𝒟 h𝒟c h𝒟d
  exact ⟨ρ, hρ, hmain⟩

lemma specialGrowthScale_pos {t : ℝ} (ht : 0 < t) : 0 < specialGrowthScale t :=
  Real.sqrt_pos.2 (by positivity)

/-- The arithmetic of the scales: with `x = √(ab)/h_n ≥ 1`, the cells fit in `D^{q'}_-[a, b]`, `m_n ≥ x - 2` and
the gain `ρ(t) √(2abn) = x/8` with `ρ(t) = 1/(8 √2 L(t))`. -/
lemma specialGrowth_arith {a b t : ℝ} (ha : 0 < a) (hb : 0 < b) (ht : 0 < t) {n : ℕ} (hn : 0 < n)
    (hx : 1 ≤ Real.sqrt (a * b) / specialGrowthSide t n) :
    0 < specialGrowthStepS a b t n ∧ 0 < specialGrowthStepT a b t n ∧
    ((specialGrowthDepth a b t n : ℝ) + 1) * specialGrowthStepT a b t n ≤ a ∧
    ((specialGrowthDepth a b t n : ℝ) + 1) * specialGrowthStepS a b t n ≤ b ∧
    Real.sqrt (a * b) / specialGrowthSide t n - 2 ≤ specialGrowthDepth a b t n ∧
    1 / (8 * Real.sqrt 2 * specialGrowthScale t) * Real.sqrt (2 * a * b * n) =
      Real.sqrt (a * b) / specialGrowthSide t n / 8 := by
  set L := specialGrowthScale t with hL
  have hL0 : 0 < L := specialGrowthScale_pos ht
  have hsn : 0 < Real.sqrt n := Real.sqrt_pos.2 (by exact_mod_cast hn)
  set h := specialGrowthSide t n with hh
  have hh0 : 0 < h := div_pos hL0 hsn
  set x := Real.sqrt (a * b) / h with hxdef
  have hfl : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hfl1 : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by rw [Nat.cast_one]; exact hx)
  have hdepth : (specialGrowthDepth a b t n : ℝ) + 1 = ⌊x⌋₊ := by
    simp only [specialGrowthDepth, ← hh, ← hxdef]
    rw [Nat.cast_sub hfl1, Nat.cast_one]; ring
  have hab : Real.sqrt (a * b) = Real.sqrt a * Real.sqrt b := Real.sqrt_mul ha.le b
  have hsa : 0 < Real.sqrt a := Real.sqrt_pos.2 ha
  have hsb : 0 < Real.sqrt b := Real.sqrt_pos.2 hb
  have hba : Real.sqrt (b / a) = Real.sqrt b / Real.sqrt a := Real.sqrt_div' b ha.le
  have hab' : Real.sqrt (a / b) = Real.sqrt a / Real.sqrt b := Real.sqrt_div' a hb.le
  refine ⟨mul_pos hh0 (Real.sqrt_pos.2 (div_pos hb ha)), mul_pos hh0 (Real.sqrt_pos.2 (div_pos ha hb)),
    ?_, ?_, ?_, ?_⟩
  · rw [hdepth, specialGrowthStepT, ← hh, hab']
    calc (⌊x⌋₊ : ℝ) * (h * (Real.sqrt a / Real.sqrt b)) ≤ x * (h * (Real.sqrt a / Real.sqrt b)) :=
          mul_le_mul_of_nonneg_right hfl (by positivity)
      _ = a := by rw [hxdef, hab]; field_simp; exact Real.sq_sqrt ha.le
  · rw [hdepth, specialGrowthStepS, ← hh, hba]
    calc (⌊x⌋₊ : ℝ) * (h * (Real.sqrt b / Real.sqrt a)) ≤ x * (h * (Real.sqrt b / Real.sqrt a)) :=
          mul_le_mul_of_nonneg_right hfl (by positivity)
      _ = b := by rw [hxdef, hab]; field_simp; exact Real.sq_sqrt hb.le
  · have := Nat.lt_floor_add_one x
    linarith
  · rw [hxdef, hh, specialGrowthSide, ← hL]
    have h2 : Real.sqrt (2 * a * b * n) = Real.sqrt 2 * Real.sqrt (a * b) * Real.sqrt n := by
      rw [show 2 * a * b * (n : ℝ) = 2 * (a * b) * n by ring, Real.sqrt_mul (by positivity),
        Real.sqrt_mul (by norm_num)]
    have h20 : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
    rw [h2]
    field_simp

/-- The gain `ρ(t) = 1/(8 √2 L(t))`, `L(t) = √(24/t)`, of the proof of Lemma 7.7 (the function `ρ` of the statement,
made explicit: `ρ(t) √(2abn) = √(ab)/(8 h_n)` is an eighth of the
number of levels). At `t ≤ 0` the value `√(24/t) = 0` gives the junk value `1/0 = 0`, never used: `ρ` is evaluated
at `f(x₀) > 0` only. -/
noncomputable def specialGrowthRate (t : ℝ) : ℝ := 1 / (8 * Real.sqrt 2 * specialGrowthScale t)

lemma specialGrowthRate_pos {t : ℝ} (ht : 0 < t) : 0 < specialGrowthRate t := by
  unfold specialGrowthRate
  exact one_div_pos.2 (mul_pos (mul_pos (by norm_num) (Real.sqrt_pos.2 (by norm_num)))
    (specialGrowthScale_pos ht))

/-- `ρ` is monotone on `(0, ∞)`: `L(t) = √(24/t)` is antitone there. -/
lemma specialGrowthRate_monotoneOn : MonotoneOn specialGrowthRate (Set.Ioi 0) := by
  intro s hs t _ hst
  have hs' : (0 : ℝ) < s := hs
  have hLt := specialGrowthScale_pos (lt_of_lt_of_le hs' hst)
  unfold specialGrowthRate
  refine one_div_le_one_div_of_le (mul_pos (mul_pos (by norm_num) (Real.sqrt_pos.2 (by norm_num))) hLt)
    (mul_le_mul_of_nonneg_left ?_ (by positivity))
  exact Real.sqrt_le_sqrt (div_le_div_of_nonneg_left (by norm_num) hs' hst)

/-- **Lemma 7.7, monotone form, from its steps**. On the event of
`Lemma77CellCountStep` (for the countable `𝒟`) intersected with the a.s. finiteness of every `X_{nf}`: for `n`
large, `x = √(ab)/h_n ≥ 12`, the chain (`specialGrowth_chain`, with `D = x₀ + D^{q'}_-[a, b]` and the base value
`K = ⌊s_n⌋`) gives `u_n(x₀) ≥ min(u_n(x^{+,+}), u_n(x^{-,+}), ⌊s_n⌋ + #good)`, and
`⌊s_n⌋ + #good > s_n - 1 + m_n/4 ≥ s_n + x/4 - 3/2 ≥ s_n + x/8 = s_n + ρ(f(x₀)) √(2abn)`.
(The paper's `s_n` is a minimum, attained; with the floor no attainment is needed.) -/
theorem lemma77_of_steps (hdur : Thm21DurierStmt) (hdpp : Prop21DPPStmt) (hcount : Lemma77CellCountStep.{u}) :
    Lemma77MonotoneStmt.{u} := by
  intro φ ζ R _ hspec 𝒟 h𝒟 h𝒟c _
  refine ⟨specialGrowthRate, fun t ht => specialGrowthRate_pos ht, specialGrowthRate_monotoneOn, ?_⟩
  intro U f hU hUb hf Ω _ P _ X hX
  have hfin : ∀ᵐ ω ∂P, ∀ n, (X n ω).Finite := by
    refine ae_all_iff.2 fun n => ?_
    have := (hX n).ae_finite_inter MeasurableSet.univ (hf.poissonIntensity_lt_top hUb n _)
    simpa using this
  have h𝒟0 : ∀ q ∈ 𝒟, q ≠ 0 := fun q hq => φ.ne_zero_of_mem_offFacetExtremeSet (h𝒟 hq)
  filter_upwards [hfin, hcount 𝒟 h𝒟c h𝒟0 U f hU hUb hf Ω P X hX] with ω hfinω hcω
  intro q hq q' hq'𝒟 x₀ hx₀ a b ha hb hbox hq'R xPP xMP hMP hPP
  set D := x₀ +ᵥ lowerRect q' a b
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have hx₀D : x₀ ∈ D := self_mem_vadd_lowerRect q' x₀ ha'.le hb'.le
  have hfx₀ : 0 < f x₀ := by have := (hbox hx₀D).2; linarith
  set L := specialGrowthScale (f x₀) with hLdef
  have hL : 0 < L := specialGrowthScale_pos hfx₀
  have hab0 : 0 < Real.sqrt ((a : ℝ) * b) / L := div_pos (Real.sqrt_pos.2 (mul_pos ha' hb')) hL
  have hlarge : ∀ᶠ n : ℕ in atTop, 12 ≤ Real.sqrt ((a : ℝ) * b) / L * Real.sqrt n :=
    ((Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop hab0).eventually_ge_atTop 12
  filter_upwards [hcω q' hq'𝒟 x₀ hx₀ a b ha hb hbox, hlarge, eventually_gt_atTop 0] with n hn hx hn0
  set A := X n ω with hAdef
  have hA : A.Finite := hfinω n
  have hxeq : Real.sqrt ((a : ℝ) * b) / specialGrowthSide (f x₀) n =
      Real.sqrt ((a : ℝ) * b) / L * Real.sqrt n := by
    rw [specialGrowthSide, ← hLdef, div_div_eq_mul_div]
    ring
  obtain ⟨hα, hβ, hTa, hSb, hm2, hgain⟩ :=
    specialGrowth_arith ha' hb' hfx₀ hn0 (by rw [hxeq]; linarith)
  set α := specialGrowthStepS a b (f x₀) n with hαdef
  set β := specialGrowthStepT a b (f x₀) n with hβdef
  set m := specialGrowthDepth a b (f x₀) n with hmdef
  -- the base value `K = ⌊s_n⌋`
  set s := sInf (heightReal φ A '' D) with hsdef
  have hbdd : BddBelow (heightReal φ A '' D) := ⟨0, by rintro _ ⟨w, -, rfl⟩; exact heightReal_nonneg _ _⟩
  have hs_le : ∀ z ∈ D, s ≤ heightReal φ A z := fun z hz => csInf_le hbdd ⟨z, hz, rfl⟩
  have hs0 : 0 ≤ s :=
    le_csInf ⟨_, x₀, hx₀D, rfl⟩ (by rintro _ ⟨w, -, rfl⟩; exact heightReal_nonneg _ _)
  set K : ℕ := ⌊s⌋₊ with hKdef
  have hK : ∀ z ∈ D, (K : ℕ∞) ≤ height φ A z := by
    intro z hz
    rw [← natCast_toNat_height hA z, Nat.cast_le]
    have : (K : ℝ) ≤ heightReal φ A z := (Nat.floor_le hs0).trans (hs_le z hz)
    simp only [heightReal] at this
    exact_mod_cast this
  have hcone : ∀ (x : Plane) (C : Set Plane), D ⊆ x +ᵥ -C → ∀ z ∈ D, x - z ∈ C := by
    intro x C hDC z hz
    obtain ⟨w, hw, rfl⟩ := hDC hz
    rw [Set.mem_neg] at hw
    have : x - (x +ᵥ w) = -w := by rw [vadd_eq_add]; abel
    rw [this]
    exact hw
  have hcell : ∀ ℓ < m, ∀ c : Fin 2, specialGrowthCell q' x₀ α β ℓ c ⊆ D :=
    fun ℓ hℓ c => specialGrowthCell_subset_lowerRect hα hβ hℓ hTa hSb c
  have hchain := specialGrowth_chain hdur hdpp hspec hq ⟨hq'R, h𝒟 hq'𝒟⟩ hA (hcone xPP _ hPP)
    (hcone xMP _ hMP) hα hβ m hcell hx₀D (K : ℕ∞) hK
  set G := (specialGrowthGoodLevels A q' x₀ α β m).card with hGdef
  -- heights as natural numbers
  rw [← natCast_toNat_height hA xPP, ← natCast_toNat_height hA xMP, ← natCast_toNat_height hA x₀] at hchain
  have hcm : ∀ a b : ℕ, ((min a b : ℕ) : ℕ∞) = min (a : ℕ∞) b := fun a b => Nat.mono_cast.map_min
  rw [← hcm, ← Nat.cast_add, ← hcm] at hchain
  have hnat : min (min (height φ A xPP).toNat (height φ A xMP).toNat) (K + G) ≤ (height φ A x₀).toNat := by
    exact_mod_cast hchain
  have hreal : min (min (heightReal φ A xPP) (heightReal φ A xMP)) ((K : ℝ) + G) ≤ heightReal φ A x₀ := by
    simp only [heightReal]
    exact_mod_cast hnat
  have hKs : s < (K : ℝ) + 1 := Nat.lt_floor_add_one s
  have hgain' : specialGrowthRate (f x₀) * Real.sqrt (2 * a * b * n) =
      Real.sqrt ((a : ℝ) * b) / specialGrowthSide (f x₀) n / 8 := hgain
  rw [hxeq] at hm2 hgain'
  refine le_trans (min_le_min le_rfl ?_) hreal
  rw [hgain']
  linarith

end ParetoPeeling
