import ParetoPeeling.Steps.Thm81.ChainShapeComplete
import ParetoPeeling.Steps.Thm81.PoissonVolumeExistence
import ParetoPeeling.Steps.Thm81.ChainShapeEnclosure

/-! # Homogeneity of the cone-chain shape

For a normalized shape `g` of a signed cone, `g (c • q) = c * g q` for `c > 0` and `q` in the
interior of the cone. This converts the moving-interval bound on `c • q`-intervals into the
bound `c g(q)` used in the lower viscosity test (proof of the lower viscosity lemma). -/

open MeasureTheory ProbabilityTheory Filter Set Topology

namespace ParetoPeeling.HigherDim

/-- The interior of a signed cone is invariant under positive scalings. -/
theorem smul_mem_interior_linfCone {d : ℕ} {k : Fin d} {s : Bool} {c : ℝ} (hc : 0 < c)
    {q : Space d} (hq : q ∈ interior (linfCone k s)) : c • q ∈ interior (linfCone k s) := by
  have hpre : (fun x : Space d => c • x) ⁻¹' linfCone k s = linfCone k s := by
    ext x
    exact linfCone_smul_iff k s hc x
  have hint : (fun x : Space d => c • x) ⁻¹' interior (linfCone k s) =
      interior ((fun x : Space d => c • x) ⁻¹' linfCone k s) :=
    (Homeomorph.smulOfNeZero c hc.ne').preimage_interior (linfCone k s)
  rw [hpre] at hint
  have hq' : q ∈ (fun x : Space d => c • x) ⁻¹' interior (linfCone k s) := by
    rw [hint]
    exact hq
  exact hq'

/-- **Homogeneity of the shape.** For `c > 0` and `q` in the interior of the cone,
`g (c • q) = c * g q`. -/
theorem isConeChainShape_smul {d : ℕ} {k : Fin d} {s : Bool} {g : Space d → ℝ}
    (hg : IsConeChainShape (linfCone k s) g) {q : Space d} (hq : q ∈ interior (linfCone k s))
    {c : ℝ} (hc : 0 < c) : g (c • q) = c * g q := by
  obtain ⟨Ω, hΩ, P, hP, Y, hY⟩ := exists_poisson_volume k
  letI := hΩ
  haveI := hP
  have h1 := hg Ω P Y hY q hq
  have h2 := hg Ω P Y hY (c • q) (smul_mem_interior_linfCone hc hq)
  have h3 : Tendsto (fun T : ℝ => c * ((∫ ω, ((coneLongestChain (linfCone k s)
      (Y ω ∩ coneInterval (linfCone k s) ((T * c) • q))).toNat : ℝ) ∂P) / (T * c)))
      atTop (𝓝 (c * g q)) :=
    Tendsto.const_mul c (h1.comp (tendsto_id.atTop_mul_const hc))
  have h4 : (fun T : ℝ => (∫ ω, ((coneLongestChain (linfCone k s)
      (Y ω ∩ coneInterval (linfCone k s) (T • (c • q)))).toNat : ℝ) ∂P) / T) =ᶠ[atTop]
      (fun T : ℝ => c * ((∫ ω, ((coneLongestChain (linfCone k s)
      (Y ω ∩ coneInterval (linfCone k s) ((T * c) • q))).toNat : ℝ) ∂P) / (T * c))) := by
    filter_upwards [eventually_ne_atTop 0] with T hT
    rw [smul_smul]
    field_simp
  exact tendsto_nhds_unique (h2.congr' h4) h3

end ParetoPeeling.HigherDim
