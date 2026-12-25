import ParetoPeeling.Proofs.Thm81.LowerViscosityOneConeFacts
import ParetoPeeling.Proofs.Thm81.LowerViscosityOneConeReflect
import ParetoPeeling.Steps.Thm81.LowerViscosityOneConeStatement

/-! # The one-active-cone lower bound (A1): the named input is proved from the moving-interval bounds

`thm81LowerOneConeAE_of_moving` proves the named input `Thm81LowerOneConeAE` from the named input
`Thm81MovingIntervalBounds`, which is the only hypothesis. On the almost-sure event of
`oneCone_ae_facts`, the chain inequality holds at every rational direction of the active cone
(`oneCone_rat_bound`), and it extends to every interior direction by continuity of the shape and
density of the rational points. The reflection `oneCone_one_le_chainHamiltonian` then gives the
Hamiltonian bound. -/

open MeasureTheory ProbabilityTheory Filter Set
open scoped InnerProductSpace

namespace ParetoPeeling.HigherDim

universe v

/-- The one-active-cone case of the lower viscosity test, from the moving-interval bounds. -/
theorem thm81LowerOneConeAE_of_moving (hMB : Thm81MovingIntervalBounds.{v}) :
    Thm81LowerOneConeAE.{v} := by
  intro d hd g hg U hU hbd hEff Ω _ P _ X hX
  filter_upwards [oneCone_ae_facts hd hg hU hbd hEff X hX hMB] with ω hω
  obtain ⟨hreal, hfinU, hocc, hties, hMIω⟩ := hω
  intro x0 hx0 ψ hψ hcpos htouch heq hact
  obtain ⟨ks, hks, huniq⟩ := hact
  obtain ⟨rt, hrt, htouch'⟩ := htouch
  have hc0 : 0 < ψ x0 := by
    rw [heq]
    exact EReal.coe_pos.1 (by rw [hreal x0]; exact hcpos)
  have hfinX : ∀ n : ℕ, 1 ≤ n → (X n ω).Finite := fun n hn => (hfinU n hn).1
  have hstrictX : ∀ n : ℕ, 1 ≤ n → ∀ x ∈ X n ω, ∀ z ∈ X n ω, x ≠ z →
      ConeLE (linfCone ks.1 ks.2) x z → z - x ∈ interior (linfCone ks.1 ks.2) :=
    fun n hn x hx z hz hxz hc =>
      hties ks n hn x ⟨hx, (hfinU n hn).2 hx⟩ z ⟨hz, (hfinU n hn).2 hz⟩ hxz hc
  have hMI : ∀ (rQ ra : Fin d → ℚ) (M : ℕ), ratPoint rQ ∈ interior (linfCone ks.1 ks.2) →
      (∀ z ∈ coneInterval (linfCone ks.1 ks.2) (ratPoint rQ), ratPoint ra + z ∈ U) →
      ∀ᶠ n : ℕ in atTop, |(n : ℝ) ^ (-(1 / (d : ℝ))) *
        ((coneLongestChain (linfCone ks.1 ks.2)
          (X n ω ∩ {w | w - ratPoint ra ∈ coneInterval (linfCone ks.1 ks.2) (ratPoint rQ)})).toNat
          : ℝ) - g ks (ratPoint rQ)| ≤ 1 / ((M : ℝ) + 1) :=
    fun rQ ra M hq hcont => hMIω ks rQ ra M hq hcont
  -- the chain inequality at the rational directions
  have hrat : ∀ rq : Fin d → ℚ, ratPoint rq ∈ interior (linfCone ks.1 ks.2) →
      ∀ θ : ℝ, 0 < θ →
        g ks (ratPoint rq) ≤ -⟪gradient ψ x0, ratPoint rq⟫_ℝ + θ :=
    fun rq hq θ hθ => oneCone_rat_bound hd hg ks hU hfinX hstrictX hMI hx0 hψ
      (c := fun x => (lowerHalfRelaxedLimit (fun n => rescaledHeight linfNorm n (X n ω)) x).toReal)
      hreal heq hc0 hrt htouch' hks huniq hocc hq hθ
  -- the chain inequality at every interior direction, by continuity and density
  have hu : ∀ q ∈ interior (linfCone ks.1 ks.2), g ks q ≤ -⟪gradient ψ x0, q⟫_ℝ := by
    intro q0 hq0
    refine le_of_forall_pos_le_add (fun θ hθ => ?_)
    have hgc : ContinuousAt (g ks) q0 :=
      (hg ks).2.1.continuousAt (mem_interior_iff_mem_nhds.1 hq0)
    obtain ⟨δ1, hδ1, hδ1ball⟩ := Metric.continuousAt_iff.1 hgc (θ / 3) (by positivity)
    obtain ⟨rI, hrI, hballI⟩ := Metric.isOpen_iff.1 isOpen_interior q0 hq0
    obtain ⟨δ2, hδ2, hδ2'⟩ : ∃ δ2 : ℝ, 0 < δ2 ∧ ‖gradient ψ x0‖ * δ2 ≤ θ / 3 :=
      ⟨θ / (3 * (‖gradient ψ x0‖ + 1)), by positivity, by
        rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith [norm_nonneg (gradient ψ x0)]⟩
    have hmin : (0 : ℝ) < min (min δ1 rI) δ2 := lt_min (lt_min hδ1 hrI) hδ2
    obtain ⟨rq, hrq⟩ := exists_ratPoint_near q0 hmin
    have hd1 : dist (ratPoint rq) q0 < δ1 := by
      rw [dist_eq_norm]
      exact lt_of_lt_of_le hrq ((min_le_left _ _).trans (min_le_left _ _))
    have hdI : dist (ratPoint rq) q0 < rI := by
      rw [dist_eq_norm]
      exact lt_of_lt_of_le hrq ((min_le_left _ _).trans (min_le_right _ _))
    have hd2 : ‖ratPoint rq - q0‖ < δ2 := lt_of_lt_of_le hrq (min_le_right _ _)
    have hqint : ratPoint rq ∈ interior (linfCone ks.1 ks.2) := hballI (by
      rw [Metric.mem_ball]
      exact hdI)
    have hG := hδ1ball hd1
    rw [Real.dist_eq] at hG
    obtain ⟨hGlo, hGhi⟩ := abs_lt.1 hG
    have hR := hrat rq hqint (θ / 3) (by positivity)
    have hpq : |⟪gradient ψ x0, ratPoint rq - q0⟫_ℝ| ≤ θ / 3 := by
      refine (abs_real_inner_le_norm _ _).trans ?_
      exact (mul_le_mul_of_nonneg_left hd2.le (norm_nonneg _)).trans hδ2'
    rw [inner_sub_right] at hpq
    have hpq' := (abs_le.1 hpq).1
    linarith
  exact oneCone_one_le_chainHamiltonian hg ks hks hu

end ParetoPeeling.HigherDim
