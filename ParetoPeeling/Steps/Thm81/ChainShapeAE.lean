import ParetoPeeling.Steps.Thm81.ChainShapeComplete
import ParetoPeeling.Steps.Thm81.PoissonRecenter

/-! Almost sure chain-shape convergence along translates of Poisson clouds (THM81 (S) at a
general base point), by Borel-Cantelli from the complete convergence in `ChainShapeComplete`.
Talagrand enters only through the explicit hypothesis of `chain_shape_complete`. -/

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal

namespace ParetoPeeling.HigherDim

/-- Translating a homogeneous Poisson cloud of intensity `n` keeps it homogeneous. -/
theorem poisson_translate_intensity_univ {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → Set (Space d)} {n : ℕ}
    (hX : IsPoissonPointProcess P X (poissonIntensity (Set.univ : Set (Space d)) n))
    (a : Space d) :
    IsPoissonPointProcess P (fun ω => (fun z : Space d => z - a) '' X ω)
      (poissonIntensity (Set.univ : Set (Space d)) n) := by
  have h := poisson_recenter_restricted hX a
  rwa [Set.preimage_univ] at h

/-- **Almost sure chain-shape convergence at a fixed translate** (THM81 (S) with a general
`a`). For a fixed `a`, almost surely `n ^ (-1/d) · ℓ_K(((· - a) '' X n) ∩ [0,q]_K) → g q`. -/
theorem chain_shape_ae_recentered {d : ℕ} [NeZero d] (hTal : TalagrandProductConcentrationInput)
    (k : Fin d) (s : Bool) (g : Space d → ℝ) (hg : IsConeChainShape (linfCone k s) g)
    (q : Space d) (hq : q ∈ interior (linfCone k s)) (hgq : 0 < g q)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → Set (Space d))
    (hX : ∀ n : ℕ, 1 ≤ n →
      IsPoissonPointProcess P (X n) (poissonIntensity (Set.univ : Set (Space d)) n))
    (a : Space d) :
    ∀ᵐ ω ∂P, ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      |(n : ℝ) ^ (-(1 / (d : ℝ))) * ((coneLongestChain (linfCone k s)
        ((fun z : Space d => z - a) '' X n ω ∩ coneInterval (linfCone k s) q)).toNat : ℝ) -
        g q| ≤ ε := by
  have hX' : ∀ n : ℕ, 1 ≤ n → IsPoissonPointProcess P
      (fun ω => (fun z : Space d => z - a) '' X n ω)
      (poissonIntensity (Set.univ : Set (Space d)) n) :=
    fun n hn => poisson_translate_intensity_univ (hX n hn) a
  have hBC : ∀ m : ℕ, ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop,
      ¬ (1 / ((m : ℝ) + 1) < |(n : ℝ) ^ (-(1 / (d : ℝ))) * ((coneLongestChain (linfCone k s)
        ((fun z : Space d => z - a) '' X n ω ∩ coneInterval (linfCone k s) q)).toNat : ℝ) -
        g q|) := by
    intro m
    have hpos : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
    have hsum := chain_shape_complete hTal k s g hg q hq hgq P
      (fun n ω => (fun z : Space d => z - a) '' X n ω) hX' _ hpos
    have hfin : ∑' n : ℕ, P {ω | 1 / ((m : ℝ) + 1) < |(n : ℝ) ^ (-(1 / (d : ℝ))) *
        ((coneLongestChain (linfCone k s)
          ((fun z : Space d => z - a) '' X n ω ∩ coneInterval (linfCone k s) q)).toNat : ℝ) -
        g q|} ≠ ⊤ := by
      have hcongr : ∀ n : ℕ, P {ω | 1 / ((m : ℝ) + 1) < |(n : ℝ) ^ (-(1 / (d : ℝ))) *
          ((coneLongestChain (linfCone k s)
            ((fun z : Space d => z - a) '' X n ω ∩ coneInterval (linfCone k s) q)).toNat : ℝ) -
          g q|} = ENNReal.ofReal (P.real {ω | 1 / ((m : ℝ) + 1) < |(n : ℝ) ^ (-(1 / (d : ℝ))) *
          ((coneLongestChain (linfCone k s)
            ((fun z : Space d => z - a) '' X n ω ∩ coneInterval (linfCone k s) q)).toNat : ℝ) -
          g q|}) := fun n => (ENNReal.ofReal_toReal (measure_ne_top P _)).symm
      rw [tsum_congr hcongr, ← ENNReal.ofReal_tsum_of_nonneg (fun n => measureReal_nonneg) hsum]
      exact ENNReal.ofReal_ne_top
    exact MeasureTheory.ae_eventually_notMem hfin
  have hall : ∀ᵐ ω ∂P, ∀ m : ℕ, ∀ᶠ n : ℕ in atTop,
      ¬ (1 / ((m : ℝ) + 1) < |(n : ℝ) ^ (-(1 / (d : ℝ))) * ((coneLongestChain (linfCone k s)
        ((fun z : Space d => z - a) '' X n ω ∩ coneInterval (linfCone k s) q)).toNat : ℝ) -
        g q|) :=
    ae_all_iff.2 hBC
  filter_upwards [hall] with ω hω ε hε
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
  filter_upwards [hω m] with n hn
  exact (not_lt.1 hn).trans hm.le

end ParetoPeeling.HigherDim
