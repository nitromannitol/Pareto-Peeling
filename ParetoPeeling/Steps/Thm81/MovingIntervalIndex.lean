import ParetoPeeling.Steps.Thm81.ChainShapeComplete
import ParetoPeeling.Steps.Thm81.ChainShapeAE
import ParetoPeeling.Steps.Thm81.ChainShapeEnclosure

/-! # Per-index chain bound for translated cone intervals, uniform over probability spaces

For a homogeneous Poisson cloud of intensity `n` (on any probability space) and a translate
`a`, the normalized longest cone chain in the translated interval `a + [0, q]_K` is within `ε`
of `g_K(q)` with probability at most `4 exp(-c n^{1/d})`, once `n^{1/d}` is large. The constant
does not depend on the space or on the cloud. This is the per-index form of
`chain_shape_complete`, and it is the homogeneous input of the Borel-Cantelli step for the
moving-interval bounds. -/

open MeasureTheory ProbabilityTheory Filter Set Topology

namespace ParetoPeeling.HigherDim

/-- **Per-index bound, uniform over probability spaces.** -/
theorem chain_index_bound_uniform {d : ℕ} [NeZero d]
    (hTal : TalagrandProductConcentrationInput)
    (k : Fin d) (s : Bool) (g : Space d → ℝ) (hg : IsConeChainShape (linfCone k s) g)
    (q : Space d) (hq : q ∈ interior (linfCone k s)) (hgq : 0 < g q) (ε : ℝ) (hε : 0 < ε) :
    ∃ T₀ : ℝ, 0 < T₀ ∧ ∀ n : ℕ, 1 ≤ n → T₀ ≤ (n : ℝ) ^ (1 / (d : ℝ)) →
      ∀ (a : Space d) (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (Y : Ω → Set (Space d)),
        IsPoissonPointProcess P Y (poissonIntensity (Set.univ : Set (Space d)) n) →
        P.real {ω | ε < |(n : ℝ) ^ (-(1 / (d : ℝ))) *
          ((coneLongestChain (linfCone k s)
            (Y ω ∩ (fun z : Space d => z - a) ⁻¹' coneInterval (linfCone k s) q)).toNat : ℝ) -
              g q|} ≤
          4 * Real.exp (-((ε ^ 2 / (16 * (2 * (g q + ε) + ε))) * (n : ℝ) ^ (1 / (d : ℝ)))) := by
  obtain ⟨T₀, hT₀, hdev⟩ := chain_unit_deviation hTal k s g hg q hq hgq ε hε
  refine ⟨T₀, hT₀, fun n hn hT a Ω _ P _ Y hY => ?_⟩
  have hd : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
  obtain ⟨T, hTdef⟩ : ∃ T : ℝ, T = (n : ℝ) ^ (1 / (d : ℝ)) := ⟨_, rfl⟩
  have hTpos : 0 < T := by
    rw [hTdef]
    exact Real.rpow_pos_of_pos (by exact_mod_cast (show 0 < n by omega)) _
  have hTd : T ^ d = (n : ℝ) := by
    rw [hTdef, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _), one_div,
      inv_mul_cancel₀ hd.ne', Real.rpow_one]
  have hT0 : T₀ ≤ T := by rw [hTdef]; exact hT
  have hYa := poisson_translate_intensity_univ hY a
  have hYu := poisson_scale_to_unit hn hYa T hTpos hTd
  have hev := hdev T hT0 Ω P
    (fun ω => (fun x : Space d => T • x) '' ((fun z : Space d => z - a) '' Y ω)) hYu
  have hset : {ω | ε < |(n : ℝ) ^ (-(1 / (d : ℝ))) *
      ((coneLongestChain (linfCone k s)
        (Y ω ∩ (fun z : Space d => z - a) ⁻¹' coneInterval (linfCone k s) q)).toNat : ℝ) - g q|} =
      {ω | ε * T < |((coneLongestChain (linfCone k s)
        ((fun x : Space d => T • x) '' ((fun z : Space d => z - a) '' Y ω) ∩
          coneInterval (linfCone k s) (T • q))).toNat : ℝ) - T * g q|} := by
    ext ω
    simp only [mem_setOf_eq]
    rw [← coneLongestChain_sub_image_inter k s (Y ω) (coneInterval (linfCone k s) q) a,
      coneLongestChain_smul_inter k s hTpos ((fun z : Space d => z - a) '' Y ω) q,
      Real.rpow_neg (Nat.cast_nonneg _), ← hTdef]
    have e : T⁻¹ * ((coneLongestChain (linfCone k s)
        ((fun z : Space d => z - a) '' Y ω ∩ coneInterval (linfCone k s) q)).toNat : ℝ) - g q =
        T⁻¹ * (((coneLongestChain (linfCone k s)
        ((fun z : Space d => z - a) '' Y ω ∩ coneInterval (linfCone k s) q)).toNat : ℝ) -
          T * g q) := by
      field_simp
    rw [e]
    exact lt_abs_inv_mul_iff hTpos
  rw [hset, ← hTdef]
  exact hev

end ParetoPeeling.HigherDim
