import ParetoPeeling.Steps.Corrected.ConstantConvexEnvelopeBound

/-! # Real-valued supporting-envelope estimates -/

open MeasureTheory Filter Set
open scoped ENNReal InnerProductSpace Topology

namespace ParetoPeeling

universe u

/-- A finite height, rescaled at a positive index, is the real representative
of the extended nonnegative quotient used in the chain estimates. -/
theorem ofReal_rescaledHeight_eq {φ : PlanarNorm} {A : Set Plane} (hA : A.Finite)
    {n : ℕ} (hn : 0 < n) (x : Plane) :
    ENNReal.ofReal (rescaledHeight φ n A x) =
      (height φ A x : ℝ≥0∞) / (n : ℝ≥0∞) ^ (1 / 2 : ℝ) := by
  have hs : 0 < Real.sqrt n := Real.sqrt_pos.2 (by exact_mod_cast hn)
  rw [natCast_rpow_half, ← ENat.coe_toNat (height_ne_top hA x), ENat.toENNReal_coe,
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_div_of_pos hs]
  congr 1
  unfold rescaledHeight heightReal
  rw [Real.rpow_neg (by exact_mod_cast (Nat.cast_nonneg n)), ← Real.sqrt_eq_rpow]
  ring

/-- The support envelope bounds the real rescaled heights along every
convergent sequence, uniformly in the choice of the sequence on one event. -/
theorem ae_constant_convergent_rescaledHeight_bound (hI : LongestChainBoxInput)
    (φ : PlanarNorm) (hφ : φ.HasBoundaryFacet) (U : Set Plane) (f : Plane → ℝ) (hU : IsOpen U)
    (hUb : Bornology.IsBounded U) (hf : IsAdmissibleDensity U f)
    (c : ℝ) (hc : 0 < c) (hconst : ∀ x ∈ U, f x = c)
    (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → Set Plane)
    (hX : ∀ n, IsPoissonPointProcess P (X n)
      (poissonIntensity U fun x => (n : ℝ) * f x)) :
    ∀ᵐ ω ∂P, ∀ x ∈ closure U, ∀ y : ℕ → Plane, Tendsto y atTop (𝓝 x) →
      ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
        rescaledHeight φ n (X n ω) (y n) < constantConvexEnvelope φ U c x + ε := by
  have hfin : ∀ᵐ ω ∂P, ∀ n, (X n ω).Finite := ae_all_iff.2 fun n =>
    ((hX n).ae_finite_inter MeasurableSet.univ (hf.poissonIntensity_lt_top hUb n univ)).mono
      fun ω hω => by rwa [inter_univ] at hω
  filter_upwards [ae_constant_convergent_height_envelope_bound hI φ hφ U f hU hUb hf c hc hconst Ω P X hX,
    hfin] with ω hω hfin
  intro x hx y hy ε hε
  have henv := constantConvexEnvelope_nonneg φ hUb c hx
  have hlt : ENNReal.ofReal (constantConvexEnvelope φ U c x) <
      ENNReal.ofReal (constantConvexEnvelope φ U c x + ε) :=
    (ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by linarith)
  have hev := Filter.eventually_lt_of_limsup_lt ((hω x hx y hy).trans_lt hlt)
  filter_upwards [hev, eventually_ge_atTop 1] with n hn hn1
  rw [← ofReal_rescaledHeight_eq (hfin n) (by omega) (y n)] at hn
  exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).1 hn

end ParetoPeeling
