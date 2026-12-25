import ParetoPeeling.Steps.Sec8.Thm81
import ParetoPeeling.Proofs.Sec8.Thm81Support
import ParetoPeeling.Proofs.Sec8.Thm81Domain
import ParetoPeeling.Proofs.Sec8.Thm81Height

/-! Deterministic geometry for the thin-domain reduction of Theorem 8.1. -/

open Set
open scoped Topology
namespace ParetoPeeling.Thm81

/-- The thin prism is open. -/
theorem thinDomain_isOpen (δ : ℝ) : IsOpen (thinDomain δ) := by
  have hc (i : Fin 3) : Continuous (fun x : Space3 => x i) := PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i
  exact (isOpen_lt ((hc 0).sub (hc 1)).abs continuous_const).inter
    ((isOpen_lt ((hc 0).add (hc 1)).abs continuous_const).inter
      (isOpen_lt (hc 2).abs continuous_const))

/-- Each thin prism of width less than one lies in a fixed Euclidean ball. -/
theorem thinDomain_isBounded {δ : ℝ} (hδ : δ < 1) : Bornology.IsBounded (thinDomain δ) := by
  apply isBounded_iff_forall_norm_le.mpr
  refine ⟨3, ?_⟩
  intro x hx
  rcases hx with ⟨hd, hs, hz⟩
  have hd' := abs_lt.mp hd
  have hs' := abs_lt.mp hs
  have hz' := abs_lt.mp hz
  have hx0 : |x 0| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
  have hx1 : |x 1| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
  have h0 : (x 0)^2 < 1 := by nlinarith [sq_abs (x 0), abs_nonneg (x 0)]
  have h1 : (x 1)^2 < 1 := by nlinarith [sq_abs (x 1), abs_nonneg (x 1)]
  have h2 : (x 2)^2 < 1 := by nlinarith [sq_abs (x 2), abs_nonneg (x 2)]
  have hsquare := EuclideanSpace.real_norm_sq_eq x
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at hsquare
  change ‖x‖ ^ 2 = (x 0)^2 + ((x 1)^2 + (x 2)^2) at hsquare
  have hn : 0 ≤ ‖x‖ := norm_nonneg x
  nlinarith

/-- A point has witnesses in the positive and negative coordinate cones. -/
def HasSignedConeWitnesses {d : ℕ} (A : Set (HigherDim.Space d))
    (x : HigherDim.Space d) : Prop :=
  ∀ i : Fin d, (∃ a ∈ A, (a - x) i = HigherDim.linfNorm (a - x)) ∧
    (∃ a ∈ A, -(a - x) i = HigherDim.linfNorm (a - x))

/-- A witness in each signed ℓ∞ cone makes the point Pareto efficient. -/
theorem mem_paretoHull_of_signedConeWitnesses {d : ℕ}
    {A : Set (HigherDim.Space d)} {x : HigherDim.Space d}
    (h : HasSignedConeWitnesses A x) : x ∈ HigherDim.paretoHull HigherDim.linfNorm A := by
  intro y hy
  have hex : ∃ i : Fin d, y i ≠ x i := by
    by_contra hn
    apply hy
    ext i
    exact not_ne_iff.mp (not_exists.mp hn i)
  obtain ⟨i, hi⟩ := hex
  rcases lt_or_gt_of_ne hi with hlt | hgt
  · obtain ⟨a, ha, haeq⟩ := (h i).1
    refine ⟨a, ha, ?_⟩
    have hbound : |(a - y) i| ≤ HigherDim.linfNorm (a - y) := by
      simpa [HigherDim.linfNorm, Real.norm_eq_abs] using
        (norm_le_pi_norm (WithLp.ofLp (a - y)) i)
    have habs := le_abs_self ((a - y) i)
    simp only [PiLp.sub_apply] at haeq hbound habs
    linarith
  · obtain ⟨a, ha, haeq⟩ := (h i).2
    refine ⟨a, ha, ?_⟩
    have hbound : |(a - y) i| ≤ HigherDim.linfNorm (a - y) := by
      simpa [HigherDim.linfNorm, Real.norm_eq_abs] using
        (norm_le_pi_norm (WithLp.ofLp (a - y)) i)
    have habs := neg_le_abs ((a - y) i)
    simp only [PiLp.sub_apply] at haeq hbound habs
    linarith

/-- The local signed-cone criterion needed by the peeling induction. -/
theorem mem_interior_paretoHull_of_eventually_signedConeWitnesses {d : ℕ}
    {A : Set (HigherDim.Space d)} {x : HigherDim.Space d}
    (h : ∀ᶠ z in nhds x, HasSignedConeWitnesses A z) :
    x ∈ interior (HigherDim.paretoHull HigherDim.linfNorm A) := by
  exact mem_interior_iff_mem_nhds.mpr (h.mono fun _ hz => mem_paretoHull_of_signedConeWitnesses hz)

/-- Strict cone witnesses supply a robust local Pareto-hull criterion. -/
def HasStrictSignedConeWitnesses {d : ℕ} (A : Set (HigherDim.Space d))
    (x : HigherDim.Space d) : Prop :=
  ∀ i : Fin d, (∃ a ∈ A, 0 < (a - x) i ∧
      ∀ j, j ≠ i → |(a - x) j| < (a - x) i) ∧
    (∃ a ∈ A, 0 < -(a - x) i ∧
      ∀ j, j ≠ i → |(a - x) j| < -(a - x) i)

private theorem linfNorm_eq_of_dominant {d : ℕ} (v : HigherDim.Space d)
    (i : Fin d) (h : ∀ j, |v j| ≤ v i) : HigherDim.linfNorm v = v i := by
  have hi : 0 ≤ v i := le_trans (abs_nonneg _) (h i)
  apply le_antisymm
  · exact (pi_norm_le_iff_of_nonneg hi).2 (fun j => by simpa [Real.norm_eq_abs] using h j)
  · have := norm_le_pi_norm (WithLp.ofLp v) i
    exact (le_abs_self (v i)).trans (by simpa [HigherDim.linfNorm, Real.norm_eq_abs] using this)

/-- Strict witnesses imply the six-cone criterion locally (in any finite dimension). -/
theorem eventually_signedConeWitnesses_of_strict {d : ℕ}
    {A : Set (HigherDim.Space d)} {x : HigherDim.Space d}
    (h : HasStrictSignedConeWitnesses A x) :
    ∀ᶠ z in nhds x, HasSignedConeWitnesses A z := by
  classical
  have hc (a : HigherDim.Space d) (i : Fin d) :
      Continuous (fun z : HigherDim.Space d => (a - z) i) :=
    (PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) i).comp (continuous_const.sub continuous_id)
  have hp (i : Fin d) : ∀ᶠ z in nhds x,
      ∃ a ∈ A, (a - z) i = HigherDim.linfNorm (a - z) := by
    obtain ⟨a, ha, hpos, hdom⟩ := (h i).1
    have hpos' : ∀ᶠ z in nhds x, 0 < (a - z) i :=
      (isOpen_lt continuous_const (hc a i)).mem_nhds hpos
    have hdom' : ∀ j : Fin d, ∀ᶠ z in nhds x,
        j ≠ i → |(a - z) j| < (a - z) i := by
      intro j
      by_cases hji : j = i
      · exact Filter.Eventually.of_forall (fun _ hj => (hj hji).elim)
      · filter_upwards [(isOpen_lt (hc a j).abs (hc a i)).mem_nhds (hdom j hji)] with z hz _
        exact hz
    filter_upwards [hpos', Filter.eventually_all.mpr hdom'] with z hz hdz
    refine ⟨a, ha, ?_⟩
    symm
    apply linfNorm_eq_of_dominant _ i
    intro j
    by_cases hji : j = i
    · subst j
      exact le_of_eq (abs_of_pos hz)
    · exact le_of_lt (hdz j hji)
  have hn (i : Fin d) : ∀ᶠ z in nhds x,
      ∃ a ∈ A, -(a - z) i = HigherDim.linfNorm (a - z) := by
    obtain ⟨a, ha, hpos, hdom⟩ := (h i).2
    have hpos' : ∀ᶠ z in nhds x, 0 < -(a - z) i :=
      (isOpen_lt continuous_const (hc a i).neg).mem_nhds hpos
    have hdom' : ∀ j : Fin d, ∀ᶠ z in nhds x,
        j ≠ i → |(a - z) j| < -(a - z) i := by
      intro j
      by_cases hji : j = i
      · exact Filter.Eventually.of_forall (fun _ hj => (hj hji).elim)
      · filter_upwards [(isOpen_lt (hc a j).abs (hc a i).neg).mem_nhds (hdom j hji)] with z hz _
        exact hz
    filter_upwards [hpos', Filter.eventually_all.mpr hdom'] with z hz hdz
    refine ⟨a, ha, ?_⟩
    have heq : HigherDim.linfNorm (-(a - z)) = (-(a - z)) i := by
      apply linfNorm_eq_of_dominant _ i
      intro j
      simp only [PiLp.neg_apply, abs_neg]
      by_cases hji : j = i
      · subst j
        exact le_of_eq (abs_of_neg (neg_pos.mp hz))
      · exact le_of_lt (hdz j hji)
    have hnorm : HigherDim.linfNorm (-(a - z)) = HigherDim.linfNorm (a - z) := by
      simp only [HigherDim.linfNorm, WithLp.ofLp_neg, norm_neg]
    rw [hnorm] at heq
    simpa only [PiLp.neg_apply] using heq.symm
  filter_upwards [Filter.eventually_all.mpr hp, Filter.eventually_all.mpr hn] with z hz₁ hz₂ i
  exact ⟨hz₁ i, hz₂ i⟩

/-- Interior cone witnesses put the base point in the interior of the Pareto hull. -/
theorem mem_interior_paretoHull_of_strict_signedConeWitnesses {d : ℕ}
    {A : Set (HigherDim.Space d)} {x : HigherDim.Space d}
    (h : HasStrictSignedConeWitnesses A x) :
    x ∈ interior (HigherDim.paretoHull HigherDim.linfNorm A) :=
  mem_interior_paretoHull_of_eventually_signedConeWitnesses
    (eventually_signedConeWitnesses_of_strict h)

/-- The thin-domain counterexample follows from admissibility, viscosity,
    and Poisson growth; the exponent comparison is already proved. -/
theorem not_thm81_of_geometric_and_growth_steps
    (hU : ThinDomainAdmissible) (hvis : ThinDomainViscosityCenter)
    (hgrowth : ThinDomainPoissonGrowth) : ¬ Thm81LInfConvergenceStmt.{0} :=
  not_thm81_of_thin_domain_steps hU hvis hgrowth thinExponentSeparation_holds

/-- Interior witnesses in every signed cone advance the peeling recursion by one layer. -/
theorem mem_interior_peel_succ_of_strict_signedConeWitnesses {d : ℕ}
    {A : Set (HigherDim.Space d)} {x : HigherDim.Space d} {k : ℕ}
    (h : HasStrictSignedConeWitnesses
      (A ∩ interior (HigherDim.peel HigherDim.linfNorm A k)) x) :
    x ∈ interior (HigherDim.peel HigherDim.linfNorm A (k + 1)) := by
  exact mem_interior_paretoHull_of_strict_signedConeWitnesses h

/-- Strict cone witnesses remain witnesses when the point set grows. -/
theorem HasStrictSignedConeWitnesses.mono {d : ℕ}
    {A B : Set (HigherDim.Space d)} {x : HigherDim.Space d}
    (hAB : A ⊆ B) (h : HasStrictSignedConeWitnesses A x) :
    HasStrictSignedConeWitnesses B x := by
  intro i
  obtain ⟨⟨a, ha, hap, had⟩, ⟨b, hb, hbp, hbd⟩⟩ := h i
  exact ⟨⟨a, hAB ha, hap, had⟩, ⟨b, hAB hb, hbp, hbd⟩⟩

/-- A sequence of witness sets advances the peeling recursion by one layer
at each step. This deterministic induction is independent of how the
witnesses are produced. -/
theorem witness_sets_subset_interior_peel {d : ℕ}
    (A : Set (HigherDim.Space d)) (W : ℕ → Set (HigherDim.Space d))
    (hw : ∀ k x, x ∈ W (k + 1) → HasStrictSignedConeWitnesses (A ∩ W k) x) :
    ∀ k, W k ⊆ interior (HigherDim.peel HigherDim.linfNorm A k) := by
  intro k
  induction k with
  | zero => simp [HigherDim.peel]
  | succ k ih =>
    intro x hx
    apply mem_interior_peel_succ_of_strict_signedConeWitnesses
    exact (hw k x hx).mono (Set.inter_subset_inter_right A ih)

/-- Witness sets in a finite three-dimensional sample give a real height lower bound. -/
theorem le_linf_heightReal_of_witness_sets
    {A : Set Space3} (hA : A.Finite) (W : ℕ → Set Space3)
    (hw : ∀ k x, x ∈ W (k + 1) → HasStrictSignedConeWitnesses (A ∩ W k) x)
    {k : ℕ} {x : Space3} (hx : x ∈ W k) :
    (k : ℝ) ≤ HigherDim.heightReal HigherDim.linfNorm A x :=
  le_linf_heightReal_of_mem_interior_peel hA (witness_sets_subset_interior_peel A W hw k hx)

/-- The counterexample follows from the viscosity and Poisson growth steps. -/
theorem not_thm81_of_viscosity_and_growth_steps
    (hvis : ThinDomainViscosityCenter) (hgrowth : ThinDomainPoissonGrowth) :
    ¬ Thm81LInfConvergenceStmt.{0} :=
  not_thm81_of_geometric_and_growth_steps thinDomainAdmissible_holds hvis hgrowth

end ParetoPeeling.Thm81
