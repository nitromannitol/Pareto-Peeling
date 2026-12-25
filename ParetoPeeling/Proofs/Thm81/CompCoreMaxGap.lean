import ParetoPeeling.Defs.HigherDim

/-! # Theorem 8.1 comparison core: maxima and the cone gap

* `compCore_exists_global_max`: an upper semicontinuous function attains a global maximum when
  its superlevel set `{Φ ≥ M0}` is nonempty and lies in a fixed compact set (the doubled maximum of the
  comparison with every efficient-level supersolution).
* `compCore_gap_of_strict_decrease`: an upper semicontinuous `a` that strictly decreases along
  `x + q` for `q` in a closed cone minus `0` stays uniformly below `a x` on a
  bounded set `U` away from `x`, as the cone-gap lemma needs it. -/

open Set Metric
open scoped Topology

namespace ParetoPeeling.HigherDim

theorem compCore_exists_global_max {X : Type*} [TopologicalSpace X] {Φ : X → ℝ}
    (hΦ : UpperSemicontinuous Φ) {K0 : Set X} (hK0 : IsCompact K0) {p0 : X} {M0 : ℝ}
    (hp0 : M0 ≤ Φ p0) (hsub : ∀ p, M0 ≤ Φ p → p ∈ K0) :
    ∃ p, ∀ q, Φ q ≤ Φ p := by
  have hS : IsClosed (Φ ⁻¹' Ici M0) := hΦ.isClosed_preimage M0
  have hScomp : IsCompact (Φ ⁻¹' Ici M0) :=
    hK0.of_isClosed_subset hS (fun p hp => hsub p hp)
  obtain ⟨p, hpS, hmax⟩ := UpperSemicontinuousOn.exists_isMaxOn
    (show (Φ ⁻¹' Ici M0).Nonempty from ⟨p0, hp0⟩) hScomp (hΦ.upperSemicontinuousOn _)
  refine ⟨p, fun q => ?_⟩
  by_cases hq : M0 ≤ Φ q
  · exact isMaxOn_iff.1 hmax q hq
  · exact le_trans (not_le.mp hq).le (show M0 ≤ Φ p from hpS)

theorem compCore_gap_of_strict_decrease {d : ℕ} {a : Space d → ℝ} {U : Set (Space d)}
    (ha : UpperSemicontinuous a) (hU : Bornology.IsBounded U) {K : Set (Space d)}
    (hK : IsClosed K) {x : Space d} (hdec : ∀ q ∈ K, q ≠ 0 → a (x + q) < a x) :
    ∀ r > 0, ∃ η < a x, ∀ z ∈ closure U, z - x ∈ K → r ≤ dist z x → a z ≤ η := by
  intro r hr
  have hT : IsCompact (closure U ∩ {z | z - x ∈ K} ∩ {z | r ≤ dist z x}) := by
    have hcl : IsClosed (closure U ∩ {z | z - x ∈ K} ∩ {z | r ≤ dist z x}) :=
      (isClosed_closure.inter (hK.preimage (continuous_id.sub continuous_const))).inter
        (isClosed_le continuous_const (continuous_id.dist continuous_const))
    exact (hU.isCompact_closure).of_isClosed_subset hcl (fun z hz => hz.1.1)
  by_cases hne : (closure U ∩ {z | z - x ∈ K} ∩ {z | r ≤ dist z x}).Nonempty
  · obtain ⟨z, hz, hmax⟩ := UpperSemicontinuousOn.exists_isMaxOn hne hT
      (ha.upperSemicontinuousOn _)
    have hzx : z - x ≠ 0 := by
      intro h0
      have h1 : z = x := sub_eq_zero.mp h0
      have h2 : r ≤ dist z x := hz.2
      rw [h1, dist_self] at h2
      linarith
    have hlt : a z < a x := by
      have h3 := hdec (z - x) hz.1.2 hzx
      rwa [add_sub_cancel] at h3
    exact ⟨a z, hlt, fun z' hz'U hz'K hz'r => isMaxOn_iff.1 hmax z' ⟨⟨hz'U, hz'K⟩, hz'r⟩⟩
  · exact ⟨a x - 1, by linarith, fun z' hz'U hz'K hz'r =>
      (hne ⟨z', ⟨⟨hz'U, hz'K⟩, hz'r⟩⟩).elim⟩

end ParetoPeeling.HigherDim
