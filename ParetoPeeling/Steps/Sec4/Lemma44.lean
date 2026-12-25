import ParetoPeeling.Statements.Section4
import ParetoPeeling.Infra.Comparison

/-! # Lemma 4.4 (comparison principle): steps of the printed proof

The proof of Lemma 4.4 (`lemma:comparison-principle`) has two steps
and a limit:

1. `Lemma44ScalingStep`: for `ε ∈ (0, 1)`, `w^ε = (1 - ε) w` satisfies
   `H̄_φ(Dw^ε) = (1 - ε)² H̄_φ(Dw) ≤ (1 - ε)² f` in `U` in the viscosity sense.
2. `Lemma44StrictComparisonStep` ("by strict comparison [CIL92]"): a viscosity subsolution of
   `H̄_φ(Du) ≤ g` and a viscosity supersolution of `H̄_φ(Du) ≥ f` with `g < f` in `U` (here `g = (1 - ε)² f`, strict
   since `f > 0`) satisfy `sup_Ū (w - v) ≤ sup_∂U (w - v)`, in the form "`w - v ≤ c` on `∂U` implies `w - v ≤ c`
   on `Ū`" (no `sSup` junk value).
3. `lemma44_of_steps` ("sending `ε → 0⁺`"): since `w ≤ v` on `∂U`,
   `(1 - ε) w - v = (1 - ε)(w - v) - ε v ≤ -ε min_Ū v` on `∂U`, so `(1 - ε) w - v ≤ -ε min_Ū v` in `U`, and
   `ε → 0⁺` gives `w ≤ v` in `U`. The minimum of `v ∈ LSC(Ū)` over the compact `Ū` is used here; the paper leaves
   this boundedness implicit.

The continuity of `f` in `U` is used in step 2; the continuity of `H̄_φ` (Proposition 2.6) is not used:
at a maximum point of the doubled function both viscosity tests are applied with the same gradient.
-/

open Filter Set Topology

namespace ParetoPeeling

/-- **Step 1 of Lemma 4.4**: for `ε ∈ (0, 1)`, if `w` satisfies
`H̄_φ(Dw) ≤ f` in `U` in the viscosity sense, then `w^ε = (1 - ε) w` satisfies `H̄_φ(Dw^ε) ≤ (1 - ε)² f` in `U`
(the paper's `H̄_φ(Dw^ε) = (1 - ε)² H̄_φ(Dw)`, by homogeneity of degree 2 of `H̄_φ`). -/
def Lemma44ScalingStep : Prop :=
  ∀ (φ : PlanarNorm) (U : Set Plane) (f w : Plane → ℝ) (ε : ℝ), 0 < ε → ε < 1 →
    IsViscositySubsolution φ.effHamiltonian f U w →
      IsViscositySubsolution φ.effHamiltonian (fun x => (1 - ε) ^ 2 * f x) U (fun x => (1 - ε) * w x)

/-- **Step 2 of Lemma 4.4** ("by strict comparison"
[`crandall1992user`], no theorem number): let `U` be open and bounded, `f`, `g` continuous in `U` with `g < f` in
`U`, `w ∈ USC(Ū)` with `H̄_φ(Dw) ≤ g` in `U` and `v ∈ LSC(Ū)` with `H̄_φ(Dv) ≥ f` in `U`. Then
`sup_Ū (w - v) ≤ sup_∂U (w - v)`: for every real `c`, `w - v ≤ c` on `∂U` implies `w - v ≤ c` on `Ū`. -/
def Lemma44StrictComparisonStep : Prop :=
  ∀ (φ : PlanarNorm) (U : Set Plane) (f g : Plane → ℝ), IsOpen U → Bornology.IsBounded U →
    ContinuousOn f U → ContinuousOn g U → (∀ x ∈ U, g x < f x) →
    ∀ w v : Plane → ℝ, UpperSemicontinuousOn w (closure U) → LowerSemicontinuousOn v (closure U) →
      IsViscositySubsolution φ.effHamiltonian g U w → IsViscositySupersolution φ.effHamiltonian f U v →
      ∀ c : ℝ, (∀ x ∈ frontier U, w x - v x ≤ c) → ∀ x ∈ closure U, w x - v x ≤ c

/-- **Lemma 4.4 from its steps**: the scaling step and the strict
comparison step give the comparison principle, by sending `ε → 0⁺`. -/
theorem lemma44_of_steps (h1 : Lemma44ScalingStep) (h2 : Lemma44StrictComparisonStep) :
    Lemma44ComparisonStmt := by
  intro φ U f hU hUb hf0 hfc w v hw hv hsub hsup hbd x hx
  have hK : IsCompact (closure U) := hUb.isCompact_closure
  obtain ⟨xv, -, hxv⟩ := hv.exists_isMinOn ⟨x, subset_closure hx⟩ hK
  -- for each `ε ∈ (0, 1)`, `(1 - ε) w - v ≤ -ε min_Ū v` in `U`
  have key : ∀ ε : ℝ, 0 < ε → ε < 1 → (1 - ε) * w x - v x ≤ ε * -v xv := by
    intro ε hε0 hε1
    have hε1' : 0 < 1 - ε := sub_pos.2 hε1
    have hsq : (1 - ε) ^ 2 < 1 := pow_lt_one₀ hε1'.le (by linarith) two_ne_zero
    refine h2 φ U f (fun y => (1 - ε) ^ 2 * f y) hU hUb hfc (continuousOn_const.mul hfc)
      (fun y hy => mul_lt_of_lt_one_left (hf0 y hy) hsq) (fun y => (1 - ε) * w y) v
      (upperSemicontinuousOn_const_mul hε1' hw) hv (h1 φ U f w ε hε0 hε1 hsub) hsup _
      (fun y hy => ?_) x (subset_closure hx)
    have hwv := mul_le_mul_of_nonneg_left (hbd y hy) hε1'.le
    have hvy : v xv ≤ v y := isMinOn_iff.1 hxv y (frontier_subset_closure hy)
    have hεv := mul_le_mul_of_nonneg_left hvy hε0.le
    linarith
  -- `ε → 0⁺`
  by_contra hcon
  push Not at hcon
  have hvx : v xv ≤ v x := isMinOn_iff.1 hxv x (subset_closure hx)
  have hD : 0 < w x - v xv := by linarith
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = (w x - v x) / (2 * (w x - v xv)) := ⟨_, rfl⟩
  have hε0 : 0 < ε := by rw [hε]; exact div_pos (by linarith) (by linarith)
  have hε1 : ε < 1 := by rw [hε, div_lt_one (by linarith)]; linarith
  have hεD : ε * w x - ε * v xv = (w x - v x) / 2 := by
    rw [hε]
    field_simp
  have := key ε hε0 hε1
  linarith

end ParetoPeeling
