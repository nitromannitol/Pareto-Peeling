import ParetoPeeling.Steps.Corrected.InverseRootExistenceContact
import ParetoPeeling.Steps.Corrected.GeneralCorollaries
import ParetoPeeling.Steps.Corrected.GeneralTheorem
import ParetoPeeling.Proofs.Sec4.Comparison
import ParetoPeeling.Proofs.Sec2.Duality
import ParetoPeeling.Proofs.Sec4.Geometry
import ParetoPeeling.Proofs.Sec2.Durier
import ParetoPeeling.Proofs.Sec1.LevelSet

/-! # Theorem R: existence of a quasiconcave Dirichlet solution

Existence step of Theorem R. Perron's method with the barrier of Theorem G (the least
finite-witness supersolution, continuous, vanishing off `U`) and the comparison principle
(Lemma 4.4) gives a continuous viscosity solution `w` of `H̄_φ(Dw) = f` in `U`, `w = 0` on `∂U`.
It is positive in `U` (constant lower test, `H̄_φ(0) = 0 < f`). When `f^{-1/2}` is convex, its
two-point quasiconcave majorant is a subsolution (`majorant_subsolution`), hence lies below `w` by
comparison: `w` is quasiconcave and its positive superlevel sets are convex. With
`thm11InverseRootConvex_of_exists_quasiconcave` this proves Theorem R.
-/

open MeasureTheory Filter Set

namespace ParetoPeeling

universe u

namespace InverseRootExistence

/-- A nonnegative viscosity supersolution of `H(Dv) ≥ f` with `H(0) = 0 < f` is positive in `U`:
at an interior zero the constant `0` touches from below. -/
lemma pos_of_supersolution {H f : Plane → ℝ} {U : Set Plane} {w : Plane → ℝ} (hH0 : H 0 = 0)
    (hfpos : ∀ x ∈ U, 0 < f x) (hw0 : ∀ x, 0 ≤ w x) (hw : IsViscositySupersolution H f U w) :
    ∀ x ∈ U, 0 < w x := by
  intro x hx
  refine lt_of_le_of_ne (hw0 x) fun hzero => ?_
  have htest : IsSmoothTestFunctionAt (fun _ => (0 : ℝ)) x :=
    ⟨univ, univ_mem, contDiffOn_const⟩
  have := hw.2 x hx (fun _ => 0) htest ⟨1, one_pos, fun y _ => hw0 y, hzero⟩
  simp [gradient, hH0] at this
  linarith [hfpos x hx]

/-- **Existence step of Theorem R**: under the hypotheses of Theorem R there is a Dirichlet
viscosity solution of `H̄_φ(Dw) = f` whose positive closed superlevel sets are convex. -/
theorem exists_quasiconcave_dirichlet (hI : LongestChainBoxInput) (φ : PlanarNorm) (U : Set Plane)
    (f : Plane → ℝ) (hφ : φ.HasBoundaryFacet) (hU : IsOpen U) (hUb : Bornology.IsBounded U)
    (hconv : Convex ℝ U) (hcomp : IsCompatible φ U) (hf : IsAdmissibleDensity U f)
    (hinv : ConvexOn ℝ U fun x => (Real.sqrt (f x))⁻¹) :
    ∃ w : Plane → ℝ, IsViscositySolutionDirichlet φ.effHamiltonian f U w ∧
      ∀ t : ℝ, 0 < t → Convex ℝ {x ∈ closure U | t ≤ w x} := by
  obtain ⟨V, ⟨⟨C, hC⟩, hV0, -, hVout, hVsup, -⟩, -, hVc, -, -⟩ :=
    thm11General.{0} hI φ U f hφ hU hUb (lemma41 thm21 φ U hU hUb hconv) hcomp hf
  have hH0 : φ.effHamiltonian 0 = 0 := LevelSet.effHamiltonian_zero φ
  have hd : PerronData φ.effHamiltonian f U V C :=
    { isOpen := hU
      continuous_H := (prop26 φ).2
      H_zero := hH0
      f_pos := hf.2.1
      f_cont := hf.2.2
      b_cont := hVc
      b_nonneg := hV0
      b_out := hVout
      b_le := hC
      b_super := hVsup
      comparison := fun w v hw hv hws hvs hb =>
        lemma44_comparison φ U f hU hUb hf.2.1 hf.2.2 w v hw hv hws hvs hb }
  obtain ⟨w, hwc, hwD, hw0, hwV⟩ := exists_dirichlet_of_perronData hd
  have hwU : ∀ x ∉ U, w x = 0 := fun x hx =>
    le_antisymm ((hwV x).trans (hVout x hx).le) (hw0 x)
  have hwM : ∀ x, w x ≤ C := fun x => (hwV x).trans (hC x)
  have hwsub := hwD.2.1.2.1
  have hwsup := hwD.2.1.2.2
  have hwpos := pos_of_supersolution hH0 hf.2.1 hw0 hwsup
  -- the quasiconcave majorant lies below `w`
  have hWsub := majorant_subsolution hU hUb hconv (prop26 φ).2
    (fun t ht ξ => φ.effHamiltonian_smul ht ξ) hH0 hf.2.1 hf.2.2 hinv hwc hwM hw0 hwU hwpos hwsub
  have hK : IsCompact (closure U) := hUb.isCompact_closure
  have hKc : Convex ℝ (closure U) := hconv.closure
  have hWU : ∀ x ∉ U, quasiconcaveMajorant w (closure U) x = 0 := fun x hx =>
    majorant_eq_zero_of_not_mem_U hK hKc hwc hwM hw0 hconv hwU hx
  have hWw : ∀ x ∈ U, quasiconcaveMajorant w (closure U) x ≤ w x :=
    lemma44_comparison φ U f hU hUb hf.2.1 hf.2.2 _ w
      ((upperSemicontinuous_majorant hK hKc hwc hwM hw0).upperSemicontinuousOn _)
      (hwc.lowerSemicontinuous.lowerSemicontinuousOn _) hWsub hwsup
      (fun x hx => by
        rw [hWU x (by rw [hU.frontier_eq] at hx; exact hx.2)]
        exact hw0 x)
  refine ⟨w, hwD, fun t ht => ?_⟩
  intro a ha b hb s r hs hr hsr
  have hr' : r = 1 - s := by linarith
  have hc : ((a, b, s) : Plane × Plane × ℝ) ∈ pairConfigs (closure U) :=
    ⟨ha.1, hb.1, hs, by linarith⟩
  have hbar : barycenter (a, b, s) = s • a + r • b := by simp [barycenter, hr']
  have hmin := pairMin_le_majorant hwM hc
  rw [hbar] at hmin
  have htmin : t ≤ pairMin w (a, b, s) := le_min ha.2 hb.2
  have hzU : s • a + r • b ∈ U := by
    by_contra hz
    rw [hWU _ hz] at hmin
    linarith
  exact ⟨subset_closure hzU, htmin.trans (hmin.trans (hWw _ hzU))⟩

end InverseRootExistence

/-- **Theorem R** (convex inverse square-root density): the Dirichlet solution exists, has convex
positive superlevel sets, is unique, and is the almost sure uniform peeling limit. -/
theorem thm11InverseRootConvex (hI : LongestChainBoxInput) : Thm11InverseRootConvexStmt.{u} :=
  thm11InverseRootConvex_of_exists_quasiconcave hI
    fun φ U f hφ _ hU hUb hconv hcomp hf hinv =>
      InverseRootExistence.exists_quasiconcave_dirichlet hI φ U f hφ hU hUb hconv hcomp hf hinv

end ParetoPeeling
