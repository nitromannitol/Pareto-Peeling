import ParetoPeeling.Steps.Thm81.ClosedRectangleTail
import ParetoPeeling.Steps.Thm81.StrictChains

/-! Factorial upper tails for signed-cone Poisson chains. -/

open Set MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

namespace ParetoPeeling.HigherDim

/-- The orthant embedding bounds the tail of a signed-cone chain by the
factorial tail in the enclosing rectangle. -/
theorem poisson_volume_linf_chain_tail_le {d r : ℕ} (k : Fin d) (s : Bool)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → Set (Space d)} (hX : IsPoissonPointProcess P X volume)
    (q : Space d) (hq : q ∈ linfCone k s) :
    P.real {ω | (r : ℕ∞) ≤ coneLongestChain (linfCone k s)
      (X ω ∩ coneInterval (linfCone k s) q)} ≤
      (|(LinearMap.det (signedConeOrthantEquiv k s : Space d →ₗ[ℝ] Space d))⁻¹| *
        ∏ j, signedConeOrthantMap k s q j) ^ r / (r.factorial : ℝ) ^ d := by
  let A := signedConeOrthantEquiv k s
  let ρ := |(LinearMap.det (A : Space d →ₗ[ℝ] Space d))⁻¹|
  have hd : 0 < d := Fin.pos_iff_nonempty.mpr ⟨k⟩
  have hproc : IsPoissonPointProcess P (fun ω => A '' X ω) (ENNReal.ofReal ρ • volume) :=
    poisson_map_linearEquiv hX A
  have hrect : ∀ j, 0 ≤ signedConeOrthantMap k s q j := signedConeOrthantMap_nonneg k s hq
  have hsub : {ω | (r : ℕ∞) ≤ coneLongestChain (linfCone k s)
      (X ω ∩ coneInterval (linfCone k s) q)} ⊆
      {ω | ∃ x : Fin r → Space d, Function.Injective x ∧
        (∀ i, x i ∈ (A '' X ω) ∩ {z | ∀ j, z j ∈ Icc (0 : ℝ) (signedConeOrthantMap k s q j)}) ∧
        (∀ i j, i ≤ j → ∀ l, x i l ≤ x j l)} := by
    intro ω hω
    have hh := hω.trans (coneLongestChain_le_orthant_chainHeight k s
      (X ω ∩ coneInterval (linfCone k s) q))
    obtain ⟨y, hy, hyorder⟩ := exists_strictMono_of_le_chainHeight _ r hh
    refine ⟨fun i => WithLp.toLp 2 (y i), ?_, ?_, ?_⟩
    · intro i j hij
      exact hyorder.injective (congrArg WithLp.ofLp hij)
    · intro i
      obtain ⟨z, hz, heq⟩ := hy i
      constructor
      · refine ⟨z, hz.1, ?_⟩
        apply PiLp.ext
        intro j
        change signedConeOrthantMap k s z j = y i j
        exact congrFun heq j
      · have hr := signedConeOrthantMap_interval_subset k s q ⟨z, hz.2, heq⟩
        exact fun j => ⟨hr.1 j, hr.2 j⟩
    · intro i j hij l
      exact (hyorder.monotone hij) l
  exact (measureReal_mono hsub).trans
    (poisson_homogeneous_closed_rectangle_chain_le hd ρ (abs_nonneg _) hproc _ hrect)

end ParetoPeeling.HigherDim
