import ParetoPeeling.Steps.Thm81.ExpectedConeShape

/-! Lower estimates for the expected signed-cone shape. -/

open Set MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

namespace ParetoPeeling.HigherDim

/-- Superadditivity bounds the expected shape below by the expected chain
length in a single cone interval. -/
theorem expected_chain_le_expectedConeShape {d : ℕ} (k : Fin d) (s : Bool)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → Set (Space d)} (hX : IsPoissonPointProcess P X volume)
    (q : Space d) (hq : q ∈ linfCone k s) :
    (∫ ω, ((coneLongestChain (linfCone k s)
      (X ω ∩ coneInterval (linfCone k s) q)).toNat : ℝ) ∂P) ≤
      expectedConeShape k s hX q := by
  obtain ⟨L, hL, hbound⟩ := poisson_volume_linf_expected_chain_directional_limit hX k s q hq
    (poisson_volume_linf_expected_chain_normalized_bddAbove k s hX q hq)
  have hcomp := (expectedConeShape_tendsto k s hX q hq).comp
    (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop)
  have heq : L = expectedConeShape k s hX q := tendsto_nhds_unique hL hcomp
  have h := hbound 1 (by decide)
  simpa [heq] using h

/-- The directional expected shape is nonnegative on the cone. -/
theorem expectedConeShape_nonneg {d : ℕ} (k : Fin d) (s : Bool)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → Set (Space d)} (hX : IsPoissonPointProcess P X volume)
    (q : Space d) (hq : q ∈ linfCone k s) :
    0 ≤ expectedConeShape k s hX q := by
  exact (integral_nonneg (fun _ => Nat.cast_nonneg _)).trans
    (expected_chain_le_expectedConeShape k s hX q hq)

/-- A cone interval with interior endpoint contains a nonempty open set. -/
theorem volume_coneInterval_linf_pos {d : ℕ} (k : Fin d) (s : Bool)
    (q : Space d) (hq : q ∈ interior (linfCone k s)) :
    0 < volume (coneInterval (linfCone k s) q) := by
  have hz : (0 : Space d) ∈ linfCone k s := by cases s <;> simp [linfCone, linfNorm]
  have hhalf : ((1 / 2 : ℝ) • q) ∈ interior (linfCone k s) := by
    have h := (convex_linfCone k s).add_smul_mem_interior hz (by simpa using hq)
      (t := (1 / 2 : ℝ)) (by norm_num)
    simpa using h
  let U : Set (Space d) := interior (linfCone k s) ∩
    (fun x : Space d => q - x) ⁻¹' interior (linfCone k s)
  have hopen : IsOpen U := isOpen_interior.inter (isOpen_interior.preimage
    (continuous_const.sub continuous_id))
  have hnonempty : U.Nonempty := by
    refine ⟨(1 / 2 : ℝ) • q, hhalf, ?_⟩
    have heq : q - (1 / 2 : ℝ) • q = (1 / 2 : ℝ) • q := by
      ext i
      simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    change q - (1 / 2 : ℝ) • q ∈ interior (linfCone k s)
    rw [heq]
    exact hhalf
  have hsub : U ⊆ coneInterval (linfCone k s) q := by
    intro x hx
    exact ⟨interior_subset hx.1, interior_subset hx.2⟩
  exact lt_of_lt_of_le (hopen.measure_pos volume hnonempty) (measure_mono hsub)

/-- The expected cone-chain shape is strictly positive in the cone interior. -/
theorem expectedConeShape_pos_of_mem_interior {d : ℕ} (k : Fin d) (s : Bool)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → Set (Space d)} (hX : IsPoissonPointProcess P X volume)
    (q : Space d) (hq : q ∈ interior (linfCone k s)) :
    0 < expectedConeShape k s hX q := by
  let B := coneInterval (linfCone k s) q
  have hB : MeasurableSet B := (isClosed_coneInterval_linf k s q).measurableSet
  have hb : Bornology.IsBounded B := isBounded_coneInterval_linf k s q
  have hvol : 0 < volume B := volume_coneInterval_linf_pos k s q hq
  have hfin : volume B < ∞ := hb.measure_lt_top
  let E : Set Ω := {ω | (X ω ∩ B).encard = 1}
  have hlaw := (hX.hasLaw_encard_inter B hB hfin).measure_eq
    (p := fun n : ℕ∞ => n = 1) (MeasurableSet.of_discrete)
  rw [Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete] at hlaw
  have hp : 0 < (poissonMeasure (volume B).toNNReal).real {1} :=
    poissonMeasure_real_singleton_pos 1 (ENNReal.toNNReal_pos hvol.ne' hfin.ne)
  have hE : 0 < P E := by
    have hpre : ((↑) : ℕ → ℕ∞) ⁻¹' {n | n = 1} = {1} := by ext n; simp
    rw [hpre] at hlaw
    have hpos : 0 < (poissonMeasure (volume B).toNNReal) {1} :=
      ENNReal.toReal_pos_iff.mp hp |>.1
    exact hlaw.symm ▸ hpos
  let f : Ω → ℝ := fun ω => ((coneLongestChain (linfCone k s) (X ω ∩ B)).toNat : ℝ)
  have hfi : Integrable f P := poisson_volume_linf_chain_integrable hX B hB hb k s
  have hsub : E ⊆ Function.support f := by
    intro ω hω
    have hch : coneLongestChain (linfCone k s) (X ω ∩ B) = 1 := by
      rw [coneLongestChain_eq_chainHeight]
      apply le_antisymm
      · exact (Set.chainHeight_le_encard _ _).trans_eq hω
      · apply (Set.one_le_chainHeight_iff (X ω ∩ B) (ConeLE (linfCone k s))).mpr
        exact Set.encard_ne_zero.mp (by rw [hω]; simp)
    simp [f, Function.mem_support, hch]
  have hsupp : 0 < P (Function.support f) := lt_of_lt_of_le hE (measure_mono hsub)
  have hfpos : 0 < ∫ ω, f ω ∂P :=
    (integral_pos_iff_support_of_nonneg (fun _ => Nat.cast_nonneg _) hfi).2 hsupp
  exact lt_of_lt_of_le hfpos (expected_chain_le_expectedConeShape k s hX q (interior_subset hq))

end ParetoPeeling.HigherDim
