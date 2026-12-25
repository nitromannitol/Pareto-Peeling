import ParetoPeeling.Defs.Plane

/-! # Viscosity solutions and half-relaxed limits (Section 4.2)

Crandall-Lions test-function definitions of viscosity sub- and supersolutions of a first-order Hamilton-Jacobi equation
`H(Du) = f` in an open set `U ⊆ ℝ²`, the Dirichlet problem `eq:eikonal`, and the Barles-Perthame upper and lower
half-relaxed limits `u^*` and `u_*` of a sequence of functions.

The definitions are generic in the Hamiltonian `H : Plane → ℝ` (the paper's `H̄_φ`), the right side `f : Plane → ℝ` and
the set `U : Set Plane`; the paper always takes `U` open.

Conventions.
* `B(x₀, r)` is the closed ball `Metric.closedBall x₀ r`.
* "Smooth" means `C^∞`: `ContDiffOn ℝ ∞` (with `open scoped ContDiff`; `⊤` would mean analytic).
* A test function "defined in a neighborhood of `x₀`" is a total function `ψ : Plane → ℝ` that is `C^∞` on some
  neighborhood of `x₀`; its values elsewhere never matter, since the touching ball may always be shrunk into the
  neighborhood. In particular `gradient ψ x₀ = Dψ(x₀)` is the true gradient (`IsSmoothTestFunctionAt.differentiableAt`).
* `USC(U)` (functions upper semicontinuous at all points of `U`, i.e. functions on `U`) is
  `UpperSemicontinuousOn w U`, semicontinuity of the restriction of `w` to `U`.
* The half-relaxed limits take values in `EReal`: the sets in `eq:upper-half-relaxed` may be unbounded. For the same
  reason the sub- and supersolution properties are also provided for `EReal`-valued functions
  (`IsViscositySubsolutionEReal`, `IsViscositySupersolutionEReal`), which agree with the real-valued ones on
  real-valued functions (`isViscositySubsolutionEReal_coe_iff`, `isViscositySupersolutionEReal_coe_iff`).
-/

open scoped ContDiff InnerProductSpace Topology
open Filter Set

namespace ParetoPeeling

/-! ## Test functions and touching -/

/-- `ψ` is a smooth function defined in a neighborhood of `x₀` (paper Definition 4.1): it is `C^∞` on some
neighborhood `V` of `x₀`. -/
def IsSmoothTestFunctionAt (ψ : Plane → ℝ) (x₀ : Plane) : Prop :=
  ∃ V ∈ 𝓝 x₀, ContDiffOn ℝ ∞ ψ V

/-- "`ψ` touches `w` from above at `x₀`": there is `r > 0` such that `ψ ≥ w` in
`B(x₀, r)` and `ψ(x₀) = w(x₀)`. -/
def TouchesFromAbove (ψ w : Plane → ℝ) (x₀ : Plane) : Prop :=
  ∃ r > 0, (∀ y ∈ Metric.closedBall x₀ r, w y ≤ ψ y) ∧ ψ x₀ = w x₀

/-- "`ψ` touches `v` from below at `x₀`": there is `r > 0` such that `ψ ≤ v` in
`B(x₀, r)` and `ψ(x₀) = v(x₀)`. -/
def TouchesFromBelow (ψ v : Plane → ℝ) (x₀ : Plane) : Prop :=
  ∃ r > 0, (∀ y ∈ Metric.closedBall x₀ r, ψ y ≤ v y) ∧ ψ x₀ = v x₀

/-- `TouchesFromAbove` for an extended-real-valued `w`: there is `r > 0` such that `ψ ≥ w` in `B(x₀, r)` and
`ψ(x₀) = w(x₀)`; it forces `w(x₀)` to be finite. -/
def TouchesFromAboveEReal (ψ : Plane → ℝ) (w : Plane → EReal) (x₀ : Plane) : Prop :=
  ∃ r > 0, (∀ y ∈ Metric.closedBall x₀ r, w y ≤ ψ y) ∧ (ψ x₀ : EReal) = w x₀

/-- `TouchesFromBelow` for an extended-real-valued `v`: there is `r > 0` such that `ψ ≤ v` in `B(x₀, r)` and
`ψ(x₀) = v(x₀)`; it forces `v(x₀)` to be finite. -/
def TouchesFromBelowEReal (ψ : Plane → ℝ) (v : Plane → EReal) (x₀ : Plane) : Prop :=
  ∃ r > 0, (∀ y ∈ Metric.closedBall x₀ r, (ψ y : EReal) ≤ v y) ∧ (ψ x₀ : EReal) = v x₀

/-! ## Viscosity sub-, super- and solutions (Definitions 4.1 and 4.2) -/

/-- Viscosity subsolution, `H(Dw) ≤ f` in `U` (paper Definition 4.1(i)): `w ∈ USC(U)` and, for each
`x₀ ∈ U` and each smooth `ψ` defined in a neighborhood of `x₀` touching `w` from above at `x₀`,
`H(Dψ(x₀)) ≤ f(x₀)`. -/
def IsViscositySubsolution (H f : Plane → ℝ) (U : Set Plane) (w : Plane → ℝ) : Prop :=
  UpperSemicontinuousOn w U ∧
    ∀ x₀ ∈ U, ∀ ψ : Plane → ℝ, IsSmoothTestFunctionAt ψ x₀ → TouchesFromAbove ψ w x₀ →
      H (gradient ψ x₀) ≤ f x₀

/-- Viscosity supersolution, `H(Dv) ≥ f` in `U` (paper Definition 4.1(ii)): `v ∈ LSC(U)` and, for each
`x₀ ∈ U` and each smooth `ψ` defined in a neighborhood of `x₀` touching `v` from below at `x₀`,
`H(Dψ(x₀)) ≥ f(x₀)`. -/
def IsViscositySupersolution (H f : Plane → ℝ) (U : Set Plane) (v : Plane → ℝ) : Prop :=
  LowerSemicontinuousOn v U ∧
    ∀ x₀ ∈ U, ∀ ψ : Plane → ℝ, IsSmoothTestFunctionAt ψ x₀ → TouchesFromBelow ψ v x₀ →
      f x₀ ≤ H (gradient ψ x₀)

/-- Viscosity solution of `H(Du) = f` in `U` (paper Definition 4.1(iii)): `u ∈ C(U)` is both a viscosity
subsolution and a viscosity supersolution. -/
def IsViscositySolution (H f : Plane → ℝ) (U : Set Plane) (u : Plane → ℝ) : Prop :=
  ContinuousOn u U ∧ IsViscositySubsolution H f U u ∧ IsViscositySupersolution H f U u

/-- Viscosity solution of the Dirichlet problem `eq:eikonal`, `H(Du) = f` in `U`, `u = 0` on `∂U` (paper
Definition 4.2): `u ∈ C(Ū)`, `u` is a viscosity solution of `H(Du) = f` in `U`, and `u = 0` on `∂U`. -/
def IsViscositySolutionDirichlet (H f : Plane → ℝ) (U : Set Plane) (u : Plane → ℝ) : Prop :=
  ContinuousOn u (closure U) ∧ IsViscositySolution H f U u ∧ ∀ x ∈ frontier U, u x = 0

/-- Viscosity subsolution `H(Dw) ≤ f` in `U` (paper Definition 4.1(i)) for an extended-real-valued
`w`, as needed for the upper half-relaxed limit `u^*` of Proposition 4.3 (`prop:subsolution`) before it is known to
be finite. At points where `w = ±∞` no test function touches, so the condition is vacuous there; on real-valued
functions it is `IsViscositySubsolution` (`isViscositySubsolutionEReal_coe_iff`). -/
def IsViscositySubsolutionEReal (H f : Plane → ℝ) (U : Set Plane) (w : Plane → EReal) : Prop :=
  UpperSemicontinuousOn w U ∧
    ∀ x₀ ∈ U, ∀ ψ : Plane → ℝ, IsSmoothTestFunctionAt ψ x₀ → TouchesFromAboveEReal ψ w x₀ →
      H (gradient ψ x₀) ≤ f x₀

/-- Viscosity supersolution `H(Dv) ≥ f` in `U` (paper Definition 4.1(ii)) for an extended-real-valued
`v`, as needed for the lower half-relaxed limit `u_*` of Proposition 4.4 (`prop:supersolution`); on real-valued
functions it is `IsViscositySupersolution` (`isViscositySupersolutionEReal_coe_iff`). -/
def IsViscositySupersolutionEReal (H f : Plane → ℝ) (U : Set Plane) (v : Plane → EReal) : Prop :=
  LowerSemicontinuousOn v U ∧
    ∀ x₀ ∈ U, ∀ ψ : Plane → ℝ, IsSmoothTestFunctionAt ψ x₀ → TouchesFromBelowEReal ψ v x₀ →
      f x₀ ≤ H (gradient ψ x₀)

/-! ## Half-relaxed limits -/

/-- The upper half-relaxed limit `u^*` of a sequence `(u_n)` (paper eq. `eq:upper-half-relaxed`):
`u^*(x) = lim_{δ → 0⁺} sup {u_n(y) | ‖y - x‖ + n⁻¹ ≤ δ}`, with values in `EReal`.

The index runs over `n ≥ 1`: the paper's sequence starts at `n = 1` (`n⁻¹` must be finite), while `(0 : ℝ)⁻¹ = 0` in
Lean, so `n = 0` is excluded explicitly. For `δ > 0` the set is nonempty (it contains `u_n(x)` once `n⁻¹ ≤ δ`), so the
empty supremum `⊥` is never used; it may be unbounded, whence the `EReal` carrier. The map
`δ ↦ sup {u_n(y) | ‖y - x‖ + n⁻¹ ≤ δ}` is monotone (the set grows with `δ`), so its limit as `δ → 0⁺` exists in `EReal`
and equals its infimum over `δ > 0`; this infimum is the definition, and `tendsto_upperHalfRelaxedLimit` proves it is
the limit. -/
noncomputable def upperHalfRelaxedLimit (u : ℕ → Plane → ℝ) (x : Plane) : EReal :=
  ⨅ δ > (0 : ℝ), ⨆ (n : ℕ) (_ : 1 ≤ n) (y : Plane) (_ : ‖y - x‖ + (n : ℝ)⁻¹ ≤ δ), (u n y : EReal)

/-- The lower half-relaxed limit `u_*` of a sequence `(u_n)` (paper eq. `eq:lower-half-relaxed`):
`u_*(x) = lim_{δ → 0⁺} inf {u_n(y) | ‖y - x‖ + n⁻¹ ≤ δ}`, with values in `EReal`.

As for `upperHalfRelaxedLimit`, `n ≥ 1`, the set is nonempty for `δ > 0` (no empty infimum `⊤`), and it may be
unbounded below. The map `δ ↦ inf {u_n(y) | ‖y - x‖ + n⁻¹ ≤ δ}` is antitone, so its limit as `δ → 0⁺` exists and equals
its supremum over `δ > 0`; this supremum is the definition, and `tendsto_lowerHalfRelaxedLimit` proves it is the
limit. -/
noncomputable def lowerHalfRelaxedLimit (u : ℕ → Plane → ℝ) (x : Plane) : EReal :=
  ⨆ δ > (0 : ℝ), ⨅ (n : ℕ) (_ : 1 ≤ n) (y : Plane) (_ : ‖y - x‖ + (n : ℝ)⁻¹ ≤ δ), (u n y : EReal)

/-! ## Sanity lemmas -/

/-- A smooth test function at `x₀` is differentiable at `x₀`, so `gradient ψ x₀` is its true gradient `Dψ(x₀)`. -/
lemma IsSmoothTestFunctionAt.differentiableAt {ψ : Plane → ℝ} {x₀ : Plane} (h : IsSmoothTestFunctionAt ψ x₀) :
    DifferentiableAt ℝ ψ x₀ := by
  obtain ⟨V, hV, hψ⟩ := h
  exact (hψ.contDiffAt hV).differentiableAt (by simp)

/-- The upper half-relaxed limit is the limit as `δ → 0⁺` in `eq:upper-half-relaxed`. -/
lemma tendsto_upperHalfRelaxedLimit (u : ℕ → Plane → ℝ) (x : Plane) :
    Tendsto (fun δ : ℝ => ⨆ (n : ℕ) (_ : 1 ≤ n) (y : Plane) (_ : ‖y - x‖ + (n : ℝ)⁻¹ ≤ δ), (u n y : EReal))
      (𝓝[>] 0) (𝓝 (upperHalfRelaxedLimit u x)) := by
  have hmono : Monotone (fun δ : ℝ =>
      ⨆ (n : ℕ) (_ : 1 ≤ n) (y : Plane) (_ : ‖y - x‖ + (n : ℝ)⁻¹ ≤ δ), (u n y : EReal)) := by
    intro δ δ' hδ
    exact iSup₂_mono fun n _ => iSup_mono fun y => iSup_mono' fun h => ⟨h.trans hδ, le_rfl⟩
  have h := hmono.tendsto_nhdsGT 0
  rwa [sInf_image] at h

/-- The lower half-relaxed limit is the limit as `δ → 0⁺` in `eq:lower-half-relaxed`. -/
lemma tendsto_lowerHalfRelaxedLimit (u : ℕ → Plane → ℝ) (x : Plane) :
    Tendsto (fun δ : ℝ => ⨅ (n : ℕ) (_ : 1 ≤ n) (y : Plane) (_ : ‖y - x‖ + (n : ℝ)⁻¹ ≤ δ), (u n y : EReal))
      (𝓝[>] 0) (𝓝 (lowerHalfRelaxedLimit u x)) := by
  have hanti : Antitone (fun δ : ℝ =>
      ⨅ (n : ℕ) (_ : 1 ≤ n) (y : Plane) (_ : ‖y - x‖ + (n : ℝ)⁻¹ ≤ δ), (u n y : EReal)) := by
    intro δ δ' hδ
    exact iInf₂_mono fun n _ => iInf_mono fun y => iInf_mono' fun h => ⟨h.trans hδ, le_rfl⟩
  have h := hanti.tendsto_nhdsGT 0
  rwa [sSup_image] at h

/-- `u_* ≤ u^*` (paper, proof of Theorem 1.1: "the definitions directly give `u^* ≥ u_*`"). -/
lemma lowerHalfRelaxedLimit_le_upperHalfRelaxedLimit (u : ℕ → Plane → ℝ) (x : Plane) :
    lowerHalfRelaxedLimit u x ≤ upperHalfRelaxedLimit u x := by
  refine iSup₂_le fun δ₁ hδ₁ => le_iInf₂ fun δ₂ hδ₂ => ?_
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt (lt_min hδ₁ hδ₂)
  have hN1 : 1 ≤ N + 1 := Nat.le_add_left 1 N
  have hle : ‖x - x‖ + ((N + 1 : ℕ) : ℝ)⁻¹ ≤ min δ₁ δ₂ := by
    rw [sub_self, norm_zero, zero_add, ← one_div]; push_cast; exact hN.le
  calc (⨅ (n : ℕ) (_ : 1 ≤ n) (y : Plane) (_ : ‖y - x‖ + (n : ℝ)⁻¹ ≤ δ₁), (u n y : EReal))
      ≤ u (N + 1) x :=
        (iInf₂_le (N + 1) hN1).trans ((iInf_le _ x).trans (iInf_le _ (hle.trans (min_le_left _ _))))
    _ ≤ ⨆ (n : ℕ) (_ : 1 ≤ n) (y : Plane) (_ : ‖y - x‖ + (n : ℝ)⁻¹ ≤ δ₂), (u n y : EReal) :=
        le_iSup₂_of_le (N + 1) hN1 (le_iSup₂_of_le x (hle.trans (min_le_right _ _)) le_rfl)

/-- Upper semicontinuity on `U` is unchanged by viewing a real function as `EReal`-valued. -/
lemma upperSemicontinuousOn_coe_ereal_iff {w : Plane → ℝ} {U : Set Plane} :
    UpperSemicontinuousOn (fun x => (w x : EReal)) U ↔ UpperSemicontinuousOn w U := by
  constructor
  · intro h x hx y hy
    filter_upwards [h x hx (y : EReal) (EReal.coe_lt_coe_iff.2 hy)] with z hz
    exact EReal.coe_lt_coe_iff.1 hz
  · intro h x hx y hy
    obtain ⟨q, hq₁, hq₂⟩ := EReal.lt_iff_exists_real_btwn.1 hy
    filter_upwards [h x hx q (EReal.coe_lt_coe_iff.1 hq₁)] with z hz
    exact (EReal.coe_lt_coe_iff.2 hz).trans hq₂

/-- Lower semicontinuity on `U` is unchanged by viewing a real function as `EReal`-valued. -/
lemma lowerSemicontinuousOn_coe_ereal_iff {v : Plane → ℝ} {U : Set Plane} :
    LowerSemicontinuousOn (fun x => (v x : EReal)) U ↔ LowerSemicontinuousOn v U := by
  constructor
  · intro h x hx y hy
    filter_upwards [h x hx (y : EReal) (EReal.coe_lt_coe_iff.2 hy)] with z hz
    exact EReal.coe_lt_coe_iff.1 hz
  · intro h x hx y hy
    obtain ⟨q, hq₁, hq₂⟩ := EReal.lt_iff_exists_real_btwn.1 hy
    filter_upwards [h x hx q (EReal.coe_lt_coe_iff.1 hq₂)] with z hz
    exact hq₁.trans (EReal.coe_lt_coe_iff.2 hz)

lemma touchesFromAboveEReal_coe_iff {ψ w : Plane → ℝ} {x₀ : Plane} :
    TouchesFromAboveEReal ψ (fun x => (w x : EReal)) x₀ ↔ TouchesFromAbove ψ w x₀ := by
  simp only [TouchesFromAboveEReal, TouchesFromAbove, EReal.coe_le_coe_iff, EReal.coe_eq_coe_iff]

lemma touchesFromBelowEReal_coe_iff {ψ v : Plane → ℝ} {x₀ : Plane} :
    TouchesFromBelowEReal ψ (fun x => (v x : EReal)) x₀ ↔ TouchesFromBelow ψ v x₀ := by
  simp only [TouchesFromBelowEReal, TouchesFromBelow, EReal.coe_le_coe_iff, EReal.coe_eq_coe_iff]

/-- On real-valued functions the `EReal` subsolution property is the subsolution property of Definition 4.1(i). -/
lemma isViscositySubsolutionEReal_coe_iff {H f : Plane → ℝ} {U : Set Plane} {w : Plane → ℝ} :
    IsViscositySubsolutionEReal H f U (fun x => (w x : EReal)) ↔ IsViscositySubsolution H f U w := by
  simp only [IsViscositySubsolutionEReal, IsViscositySubsolution, upperSemicontinuousOn_coe_ereal_iff,
    touchesFromAboveEReal_coe_iff]

/-- On real-valued functions the `EReal` supersolution property is the supersolution property of
Definition 4.1(ii). -/
lemma isViscositySupersolutionEReal_coe_iff {H f : Plane → ℝ} {U : Set Plane} {v : Plane → ℝ} :
    IsViscositySupersolutionEReal H f U (fun x => (v x : EReal)) ↔ IsViscositySupersolution H f U v := by
  simp only [IsViscositySupersolutionEReal, IsViscositySupersolution, lowerSemicontinuousOn_coe_ereal_iff,
    touchesFromBelowEReal_coe_iff]

end ParetoPeeling
