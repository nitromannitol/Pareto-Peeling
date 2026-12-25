import ParetoPeeling.Steps.Thm81.MovingIntervalAux
import ParetoPeeling.Steps.Thm81.Chains
import ParetoPeeling.Steps.Thm81.ChainShapeEnclosure

/-! # Proof of the named input L4: upper semicontinuity of cone intervals in the endpoint

`Thm81ConeIntervalUpperSemicont` holds. Suppose not. Then for every `n` there are endpoints `r n`
with `linfNorm (r n - q) < 1 / (n + 1)` and points `z n` of the cone interval `[0, r n]_K` whose
sup-norm distance to `[0, q]_K` is at least `δ`. The points `z n` are bounded, since
`linfNorm (z n) ≤ linfNorm (r n)`. A subsequence converges to some `zs`. The cone is closed, so
`zs ∈ K` and `q - zs ∈ K`, that is `zs ∈ [0, q]_K`. Then the distance of `z (φ n)` to `zs` tends
to zero, contradicting the bound `δ`. -/

open Set Filter Topology

namespace ParetoPeeling.HigherDim

/-- The signed coordinate of the cone `linfCone k s`. -/
noncomputable def miAuxSign {d : ℕ} (k : Fin d) (s : Bool) (x : Space d) : ℝ :=
  if s then x k else -x k

lemma miAuxSign_sub {d : ℕ} (k : Fin d) (s : Bool) (x y : Space d) :
    miAuxSign k s (x - y) = miAuxSign k s x - miAuxSign k s y := by
  unfold miAuxSign
  split_ifs
  · rw [PiLp.sub_apply]
  · rw [PiLp.sub_apply]
    ring

lemma miAuxSign_le_linfNorm {d : ℕ} (k : Fin d) (s : Bool) (x : Space d) :
    miAuxSign k s x ≤ linfNorm x := by
  unfold miAuxSign
  split_ifs
  · exact (le_abs_self _).trans (abs_coordinate_le_linfNorm x k)
  · exact (neg_le_abs _).trans (abs_coordinate_le_linfNorm x k)

lemma linfNorm_nonneg_miAux {d : ℕ} (x : Space d) : 0 ≤ linfNorm x := by
  unfold linfNorm
  exact norm_nonneg _

lemma linfNorm_zero_miAux {d : ℕ} : linfNorm (0 : Space d) = 0 := by
  unfold linfNorm
  simp

lemma linfNorm_le_of_mem_coneInterval_miAux {d : ℕ} (k : Fin d) (s : Bool) {r z : Space d}
    (hz : z ∈ coneInterval (linfCone k s) r) : linfNorm z ≤ linfNorm r := by
  obtain ⟨hzK, hrzK⟩ := hz
  have h1 : miAuxSign k s z = linfNorm z := hzK
  have h2 : miAuxSign k s (r - z) = linfNorm (r - z) := hrzK
  have h3 : miAuxSign k s r = miAuxSign k s z + miAuxSign k s (r - z) := by
    rw [miAuxSign_sub]
    ring
  have h4 : miAuxSign k s r ≤ linfNorm r := miAuxSign_le_linfNorm k s r
  have h5 : 0 ≤ linfNorm (r - z) := linfNorm_nonneg_miAux _
  linarith

lemma continuous_linfNorm_miAux {d : ℕ} : Continuous (fun x : Space d => linfNorm x) := by
  unfold linfNorm
  exact continuous_norm.comp (PiLp.continuous_ofLp 2 _)

lemma isClosed_linfCone_miAux {d : ℕ} (k : Fin d) (s : Bool) : IsClosed (linfCone k s) := by
  have hc : Continuous (fun x : Space d => miAuxSign k s x) := by
    cases s
    · simp only [miAuxSign, Bool.false_eq_true, ↓reduceIte]
      exact (PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) k).neg
    · simp only [miAuxSign, ↓reduceIte]
      exact PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) k
  exact isClosed_eq hc continuous_linfNorm_miAux

lemma isCompact_linfBall_miAux {d : ℕ} (M : ℝ) :
    IsCompact {x : Space d | linfNorm x ≤ M} := by
  have hcont : Continuous (WithLp.toLp 2 : (Fin d → ℝ) → Space d) :=
    PiLp.continuous_toLp 2 _
  have heq : {x : Space d | linfNorm x ≤ M} =
      (WithLp.toLp 2 : (Fin d → ℝ) → Space d) '' Metric.closedBall (0 : Fin d → ℝ) M := by
    ext x
    constructor
    · intro hx
      refine ⟨WithLp.ofLp x, ?_, by simp⟩
      rw [Metric.mem_closedBall, dist_zero_right]
      exact hx
    · rintro ⟨y, hy, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right] at hy
      simpa [linfNorm] using hy
  rw [heq]
  exact (isCompact_closedBall 0 M).image hcont

lemma miAux_tendsto_of_linfNorm {d : ℕ} {x : ℕ → Space d} {x0 : Space d}
    (h : Tendsto (fun n => linfNorm (x n - x0)) atTop (𝓝 0)) : Tendsto x atTop (𝓝 x0) := by
  have hcoord : Tendsto (fun n => WithLp.ofLp (x n)) atTop (𝓝 (WithLp.ofLp x0)) := by
    rw [tendsto_pi_nhds]
    intro j
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) h
    rw [Real.dist_eq]
    have hb := abs_coordinate_le_linfNorm (x n - x0) j
    simpa [WithLp.ofLp_sub] using hb
  have hc := ((PiLp.continuous_toLp 2 (fun _ : Fin d => ℝ)).tendsto _).comp hcoord
  simpa [Function.comp_def] using hc

theorem thm81ConeIntervalUpperSemicont_holds : Thm81ConeIntervalUpperSemicont := by
  intro d k s q δ hδ
  by_contra hcon
  push Not at hcon
  have key : ∀ n : ℕ, ∃ r : Space d, linfNorm (r - q) < 1 / ((n : ℝ) + 1) ∧
      ∃ z ∈ coneInterval (linfCone k s) r, ∀ w ∈ coneInterval (linfCone k s) q,
        δ ≤ linfNorm (z - w) := fun n => hcon _ (by positivity)
  choose r hr hzex using key
  choose z hz hfar using hzex
  have hbound : ∀ n, z n ∈ {x : Space d | linfNorm x ≤ linfNorm q + 1} := by
    intro n
    have h1 : linfNorm (z n) ≤ linfNorm (r n) :=
      linfNorm_le_of_mem_coneInterval_miAux k s (hz n)
    have h2 : linfNorm (r n) ≤ linfNorm q + linfNorm (r n - q) := by
      have h := linfNorm_add_le' q (r n - q)
      have he : q + (r n - q) = r n := by abel
      rwa [he] at h
    have h3 : 1 / ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith
    have h4 := hr n
    show linfNorm (z n) ≤ linfNorm q + 1
    linarith
  obtain ⟨zs, _, φ, hφ, hlim⟩ :=
    (isCompact_linfBall_miAux (linfNorm q + 1)).tendsto_subseq hbound
  have hφn : ∀ n, n ≤ φ n := hφ.id_le
  have hr_lim : Tendsto (fun n => r (φ n)) atTop (𝓝 q) := by
    apply miAux_tendsto_of_linfNorm
    refine squeeze_zero (fun _ => linfNorm_nonneg_miAux _) (fun n => ?_)
      tendsto_one_div_add_atTop_nhds_zero_nat
    refine (hr (φ n)).le.trans ?_
    apply one_div_le_one_div_of_le (by positivity)
    have : (n : ℝ) ≤ φ n := by exact_mod_cast hφn n
    linarith
  have hzK : zs ∈ linfCone k s :=
    (isClosed_linfCone_miAux k s).mem_of_tendsto hlim
      (Eventually.of_forall fun n => (hz (φ n)).1)
  have hdK : q - zs ∈ linfCone k s :=
    (isClosed_linfCone_miAux k s).mem_of_tendsto (hr_lim.sub hlim)
      (Eventually.of_forall fun n => (hz (φ n)).2)
  have hzsI : zs ∈ coneInterval (linfCone k s) q := ⟨hzK, hdK⟩
  have hlin : Tendsto (fun n => linfNorm (z (φ n) - zs)) atTop (𝓝 0) := by
    have hc : Tendsto (fun x : Space d => linfNorm (x - zs)) (𝓝 zs)
        (𝓝 (linfNorm (zs - zs))) :=
      ((continuous_linfNorm_miAux.comp (continuous_id.sub continuous_const)).tendsto zs)
    have h2 := hc.comp hlim
    simpa [Function.comp_def, sub_self, linfNorm_zero_miAux] using h2
  obtain ⟨n, hn⟩ := (hlin.eventually (gt_mem_nhds hδ)).exists
  exact absurd (hfar (φ n) zs hzsI) (not_le.2 hn)

end ParetoPeeling.HigherDim
