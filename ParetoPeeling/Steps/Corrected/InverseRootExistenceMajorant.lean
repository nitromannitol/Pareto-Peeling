import ParetoPeeling.Steps.Corrected.InverseRootExistencePerron

/-! # The two-point quasiconcave majorant

Envelope lemma of Theorem R, in its
two-point form: for a function `w` on a compact convex set `K`,
`W(z) = max {min (w x, w y) : x, y ∈ K, λ ∈ [0, 1], λ x + (1 - λ) y = z}`.
Here `W ≥ w` on `K`, `W` is upper semicontinuous, and `W = 0` off `U` when `w = 0` off the convex
set `U`. If `W ≤ w`, then `w` is quasiconcave on `K`.
-/

open scoped ContDiff Topology
open Filter Set Metric

namespace ParetoPeeling

namespace InverseRootExistence

/-- Two-point configurations `(x, y, λ)` with `x, y ∈ K` and `λ ∈ [0, 1]`. -/
def pairConfigs (K : Set Plane) : Set (Plane × Plane × ℝ) := K ×ˢ K ×ˢ Icc 0 1

/-- The barycenter `λ x + (1 - λ) y` of a configuration. -/
def barycenter (c : Plane × Plane × ℝ) : Plane := c.2.2 • c.1 + (1 - c.2.2) • c.2.1

/-- The smaller of the two values of `w` at a configuration. -/
def pairMin (w : Plane → ℝ) (c : Plane × Plane × ℝ) : ℝ := min (w c.1) (w c.2.1)

/-- The two-point quasiconcave majorant of `w` on `K`. -/
noncomputable def quasiconcaveMajorant (w : Plane → ℝ) (K : Set Plane) (z : Plane) : ℝ :=
  sSup (pairMin w '' {c ∈ pairConfigs K | barycenter c = z})

lemma continuous_barycenter : Continuous barycenter := by
  unfold barycenter; fun_prop

lemma continuous_pairMin {w : Plane → ℝ} (hw : Continuous w) : Continuous (pairMin w) :=
  (hw.comp continuous_fst).min (hw.comp continuous_snd.fst)

lemma barycenter_mem {K : Set Plane} (hKc : Convex ℝ K) {c : Plane × Plane × ℝ}
    (hc : c ∈ pairConfigs K) : barycenter c ∈ K :=
  hKc hc.1 hc.2.1 hc.2.2.1 (sub_nonneg.2 hc.2.2.2) (add_sub_cancel _ _)

section Majorant

variable {w : Plane → ℝ} {K : Set Plane} {M : ℝ}

lemma isCompact_pairConfigs (hK : IsCompact K) : IsCompact (pairConfigs K) :=
  hK.prod (hK.prod isCompact_Icc)

lemma isCompact_fiber (hK : IsCompact K) (z : Plane) :
    IsCompact {c ∈ pairConfigs K | barycenter c = z} :=
  (isCompact_pairConfigs hK).inter_right (isClosed_singleton.preimage continuous_barycenter)

lemma diag_mem_fiber {z : Plane} (hz : z ∈ K) :
    ((z, z, 1) : Plane × Plane × ℝ) ∈ {c ∈ pairConfigs K | barycenter c = z} :=
  ⟨⟨hz, hz, ⟨zero_le_one, le_rfl⟩⟩, by simp [barycenter]⟩

lemma majorant_attained (hK : IsCompact K) (hw : Continuous w) {z : Plane} (hz : z ∈ K) :
    ∃ c ∈ pairConfigs K, barycenter c = z ∧ pairMin w c = quasiconcaveMajorant w K z := by
  obtain ⟨c, hc, hmax⟩ := (isCompact_fiber hK z).exists_isMaxOn ⟨_, diag_mem_fiber hz⟩
    (continuous_pairMin hw).continuousOn
  refine ⟨c, hc.1, hc.2, ?_⟩
  symm
  apply IsGreatest.csSup_eq
  exact ⟨⟨c, hc, rfl⟩, by rintro _ ⟨c', hc', rfl⟩; exact hmax hc'⟩

lemma pairMin_le_majorant (hwM : ∀ x, w x ≤ M) {c : Plane × Plane × ℝ}
    (hc : c ∈ pairConfigs K) : pairMin w c ≤ quasiconcaveMajorant w K (barycenter c) :=
  le_csSup ⟨M, by rintro _ ⟨c', -, rfl⟩; exact (min_le_left _ _).trans (hwM _)⟩ ⟨c, ⟨hc, rfl⟩, rfl⟩

lemma le_majorant (hwM : ∀ x, w x ≤ M) {z : Plane} (hz : z ∈ K) :
    w z ≤ quasiconcaveMajorant w K z := by
  have := pairMin_le_majorant hwM (diag_mem_fiber hz).1
  rw [(diag_mem_fiber hz).2] at this
  simpa [pairMin] using this

lemma majorant_eq_zero_of_not_mem (hKc : Convex ℝ K) {z : Plane} (hz : z ∉ K) :
    quasiconcaveMajorant w K z = 0 := by
  have : {c ∈ pairConfigs K | barycenter c = z} = ∅ := by
    ext c
    simp only [mem_setOf_eq, mem_empty_iff_false, iff_false, not_and]
    intro hc hbc
    exact hz (hbc ▸ barycenter_mem hKc hc)
  rw [quasiconcaveMajorant, this, image_empty, Real.sSup_empty]

lemma majorant_nonneg (hKc : Convex ℝ K) (hwM : ∀ x, w x ≤ M) (hw0 : ∀ x, 0 ≤ w x)
    (z : Plane) : 0 ≤ quasiconcaveMajorant w K z := by
  by_cases hz : z ∈ K
  · exact (hw0 z).trans (le_majorant hwM hz)
  · rw [majorant_eq_zero_of_not_mem hKc hz]

/-- The majorant vanishes off the convex set `U` outside of which `w` vanishes. -/
lemma majorant_eq_zero_of_not_mem_U {U : Set Plane} (hK : IsCompact K) (hKc : Convex ℝ K)
    (hw : Continuous w) (hwM : ∀ x, w x ≤ M) (hw0 : ∀ x, 0 ≤ w x) (hU : Convex ℝ U)
    (hwU : ∀ x ∉ U, w x = 0) {z : Plane} (hz : z ∉ U) : quasiconcaveMajorant w K z = 0 := by
  by_cases hzK : z ∈ K
  · obtain ⟨c, hc, hbc, hpc⟩ := majorant_attained hK hw hzK
    refine le_antisymm ?_ (majorant_nonneg hKc hwM hw0 z)
    rw [← hpc]
    by_contra hpos
    push Not at hpos
    simp only [pairMin] at hpos
    obtain ⟨hp1, hp2⟩ := lt_min_iff.1 hpos
    have hx : c.1 ∈ U := by
      by_contra h; rw [hwU _ h] at hp1; exact lt_irrefl _ hp1
    have hy : c.2.1 ∈ U := by
      by_contra h; rw [hwU _ h] at hp2; exact lt_irrefl _ hp2
    exact hz (hbc ▸ hU hx hy hc.2.2.1 (sub_nonneg.2 hc.2.2.2) (add_sub_cancel _ _))
  · exact majorant_eq_zero_of_not_mem hKc hzK

lemma upperSemicontinuous_majorant (hK : IsCompact K) (hKc : Convex ℝ K) (hw : Continuous w)
    (hwM : ∀ x, w x ≤ M) (hw0 : ∀ x, 0 ≤ w x) :
    UpperSemicontinuous (quasiconcaveMajorant w K) := by
  rw [upperSemicontinuous_iff_isClosed_preimage]
  intro t
  by_cases ht : t ≤ 0
  · convert isClosed_univ
    ext z
    simp only [mem_preimage, mem_Ici, mem_univ, iff_true]
    exact ht.trans (majorant_nonneg hKc hwM hw0 z)
  · push Not at ht
    have heq : quasiconcaveMajorant w K ⁻¹' Ici t =
        barycenter '' (pairConfigs K ∩ {c | t ≤ pairMin w c}) := by
      ext z
      constructor
      · intro hz
        rw [mem_preimage, mem_Ici] at hz
        have hzK : z ∈ K := by
          by_contra hzK
          rw [majorant_eq_zero_of_not_mem hKc hzK] at hz
          linarith
        obtain ⟨c, hc, hbc, hpc⟩ := majorant_attained hK hw hzK
        exact ⟨c, ⟨hc, by rw [mem_setOf_eq, hpc]; exact hz⟩, hbc⟩
      · rintro ⟨c, ⟨hc, hct⟩, rfl⟩
        exact hct.trans (pairMin_le_majorant hwM hc)
    rw [heq]
    exact (((isCompact_pairConfigs hK).inter_right
      (isClosed_le continuous_const (continuous_pairMin hw))).image continuous_barycenter).isClosed

end Majorant

end InverseRootExistence

end ParetoPeeling
