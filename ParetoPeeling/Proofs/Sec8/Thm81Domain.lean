import ParetoPeeling.Steps.Sec8.Thm81

/-! Geometry of the thin ℓ∞ Pareto-efficient domains. -/

open Set
open scoped Topology
namespace ParetoPeeling.Thm81

/-- Clamping to a symmetric interval does not increase the distance to a point
in that interval. -/
private theorem abs_sub_clamp_le {r b x : ℝ} (hr : 0 ≤ r) (hb : |b| ≤ r) :
    |b - max (-r) (min r x)| ≤ |b - x| := by
  have hb' := abs_le.mp hb
  rcases le_total x (-r) with hxl | hxl
  · rw [min_eq_right (by linarith), max_eq_left hxl]
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    linarith
  · rcases le_total x r with hxr | hxr
    · rw [min_eq_right hxr, max_eq_right hxl]
    · rw [min_eq_left hxr, max_eq_right (by linarith)]
      rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
      linarith

private theorem abs_add_sub_eq_max (a b : ℝ) :
    (|a - b| + |a + b|) / 2 = max |a| |b| := by
  simp only [abs, max_def]
  split_ifs <;> linarith

/-- The ℓ∞ norm in the two diagonal coordinates and the third coordinate. -/
theorem linfNorm_eq_diagonal (x : Space3) :
    HigherDim.linfNorm x = max ((|x 0 - x 1| + |x 0 + x 1|) / 2) |x 2| := by
  rw [abs_add_sub_eq_max]
  have hcoord (i : Fin 3) : |x i| ≤ HigherDim.linfNorm x := by
    simpa [HigherDim.linfNorm, Real.norm_eq_abs] using norm_le_pi_norm (WithLp.ofLp x) i
  apply le_antisymm
  · apply (pi_norm_le_iff_of_nonneg (le_trans (abs_nonneg _) (le_max_right _ _))).mpr
    intro i
    fin_cases i <;> simp only [Real.norm_eq_abs]
    · exact le_trans (le_max_left _ _) (le_max_left _ _)
    · exact le_trans (le_max_right _ _) (le_max_left _ _)
    · exact le_max_right _ _
  · exact max_le (max_le (hcoord 0) (hcoord 1)) (hcoord 2)

/-- The closed diamond prism containing the closure of the thin domain. -/
def closedThinDomain (δ : ℝ) : Set Space3 :=
  {x | |x 0 - x 1| ≤ δ ∧ |x 0 + x 1| ≤ 1 ∧ |x 2| ≤ 1}

private def clampSymm (r x : ℝ) : ℝ := max (-r) (min r x)

/-- Coordinatewise clamping in the diagonal coordinates. -/
noncomputable def clampThinDomain (δ : ℝ) (x : Space3) : Space3 :=
  WithLp.toLp 2 ![(clampSymm δ (x 0 - x 1) + clampSymm 1 (x 0 + x 1)) / 2,
    (clampSymm 1 (x 0 + x 1) - clampSymm δ (x 0 - x 1)) / 2,
    clampSymm 1 (x 2)]

/-- Clamping contracts the distance to each point of the closed prism. -/
theorem linfNorm_sub_clampThinDomain_le {δ : ℝ} (hδ : 0 ≤ δ)
    (a : Space3) (ha : a ∈ closedThinDomain δ) (x : Space3) :
    HigherDim.linfNorm (a - clampThinDomain δ x) ≤ HigherDim.linfNorm (a - x) := by
  have h₁ := abs_sub_clamp_le hδ ha.1 (x := x 0 - x 1)
  have h₂ := abs_sub_clamp_le (by norm_num : (0 : ℝ) ≤ 1) ha.2.1 (x := x 0 + x 1)
  have h₃ := abs_sub_clamp_le (by norm_num : (0 : ℝ) ≤ 1) ha.2.2 (x := x 2)
  change |a 0 - a 1 - clampSymm δ (x 0 - x 1)| ≤ |a 0 - a 1 - (x 0 - x 1)| at h₁
  change |a 0 + a 1 - clampSymm 1 (x 0 + x 1)| ≤ |a 0 + a 1 - (x 0 + x 1)| at h₂
  change |a 2 - clampSymm 1 (x 2)| ≤ |a 2 - x 2| at h₃
  rw [linfNorm_eq_diagonal, linfNorm_eq_diagonal]
  simp only [PiLp.sub_apply, clampThinDomain, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two] 
  have hid₁ : (a 0 - (clampSymm δ (x 0 - x 1) + clampSymm 1 (x 0 + x 1)) / 2) -
      (a 1 - (clampSymm 1 (x 0 + x 1) - clampSymm δ (x 0 - x 1)) / 2) =
      a 0 - a 1 - clampSymm δ (x 0 - x 1) := by ring
  have hid₂ : (a 0 - (clampSymm δ (x 0 - x 1) + clampSymm 1 (x 0 + x 1)) / 2) +
      (a 1 - (clampSymm 1 (x 0 + x 1) - clampSymm δ (x 0 - x 1)) / 2) =
      a 0 + a 1 - clampSymm 1 (x 0 + x 1) := by ring
  rw [hid₁, hid₂]
  apply max_le_max
  · have h₁' : (a 0 - x 0) - (a 1 - x 1) = a 0 - a 1 - (x 0 - x 1) := by ring
    have h₂' : (a 0 - x 0) + (a 1 - x 1) = a 0 + a 1 - (x 0 + x 1) := by ring
    rw [h₁', h₂']
    linarith
  · exact h₃

private theorem clampSymm_bounds {r x : ℝ} (hr : 0 ≤ r) :
    -r ≤ clampSymm r x ∧ clampSymm r x ≤ r := by
  exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

/-- The clamp takes every point into the closed diamond prism. -/
theorem clampThinDomain_mem {δ : ℝ} (hδ : 0 ≤ δ) (x : Space3) :
    clampThinDomain δ x ∈ closedThinDomain δ := by
  have h₁ := clampSymm_bounds (x := x 0 - x 1) hδ
  have h₂ := clampSymm_bounds (x := x 0 + x 1) (by norm_num : (0 : ℝ) ≤ 1)
  have h₃ := clampSymm_bounds (x := x 2) (by norm_num : (0 : ℝ) ≤ 1)
  change |(clampSymm δ (x 0 - x 1) + clampSymm 1 (x 0 + x 1)) / 2 -
      (clampSymm 1 (x 0 + x 1) - clampSymm δ (x 0 - x 1)) / 2| ≤ δ ∧
    |(clampSymm δ (x 0 - x 1) + clampSymm 1 (x 0 + x 1)) / 2 +
      (clampSymm 1 (x 0 + x 1) - clampSymm δ (x 0 - x 1)) / 2| ≤ 1 ∧
    |clampSymm 1 (x 2)| ≤ 1
  constructor
  · have heq : (clampSymm δ (x 0 - x 1) + clampSymm 1 (x 0 + x 1)) / 2 -
        (clampSymm 1 (x 0 + x 1) - clampSymm δ (x 0 - x 1)) / 2 =
        clampSymm δ (x 0 - x 1) := by ring
    rw [heq]
    exact abs_le.mpr h₁
  constructor
  · have heq : (clampSymm δ (x 0 - x 1) + clampSymm 1 (x 0 + x 1)) / 2 +
        (clampSymm 1 (x 0 + x 1) - clampSymm δ (x 0 - x 1)) / 2 =
        clampSymm 1 (x 0 + x 1) := by ring
    rw [heq]
    exact abs_le.mpr h₂
  · exact abs_le.mpr h₃

/-- The closed prism is closed in the Euclidean topology. -/
theorem closedThinDomain_isClosed (δ : ℝ) : IsClosed (closedThinDomain δ) := by
  have hc (i : Fin 3) : Continuous (fun x : Space3 => x i) :=
    PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i
  exact (isClosed_le ((hc 0).sub (hc 1)).abs continuous_const).inter
    ((isClosed_le ((hc 0).add (hc 1)).abs continuous_const).inter
      (isClosed_le (hc 2).abs continuous_const))

/-- The closure of the open prism lies in the corresponding closed prism. -/
theorem closure_thinDomain_subset_closedThinDomain (δ : ℝ) :
    closure (thinDomain δ) ⊆ closedThinDomain δ := by
  apply closure_minimal ?_ (closedThinDomain_isClosed δ)
  intro x hx
  exact ⟨le_of_lt hx.1, le_of_lt hx.2.1, le_of_lt hx.2.2⟩

/-- Every Pareto-efficient point for a subset of the prism lies in the prism. -/
theorem paretoHull_subset_closedThinDomain {δ : ℝ} (hδ : 0 ≤ δ)
    {A : Set Space3} (hA : A ⊆ closedThinDomain δ) :
    HigherDim.paretoHull HigherDim.linfNorm A ⊆ closedThinDomain δ := by
  intro x hx
  by_contra hnot
  have hne : clampThinDomain δ x ≠ x := by
    intro heq
    apply hnot
    rw [← heq]
    exact clampThinDomain_mem hδ x
  obtain ⟨a, ha, hstrict⟩ := hx (clampThinDomain δ x) hne
  exact (not_lt_of_ge (linfNorm_sub_clampThinDomain_le hδ a (hA ha) x)) hstrict

/-- The open prism is convex. -/
theorem thinDomain_convex (δ : ℝ) : Convex ℝ (thinDomain δ) := by
  let f₁ : Space3 →ₗ[ℝ] ℝ := EuclideanSpace.projₗ 0 - EuclideanSpace.projₗ 1
  let f₂ : Space3 →ₗ[ℝ] ℝ := EuclideanSpace.projₗ 0 + EuclideanSpace.projₗ 1
  let f₃ : Space3 →ₗ[ℝ] ℝ := EuclideanSpace.projₗ 2
  have hc := ((convex_Ioo (-δ) δ).linear_preimage f₁).inter
    (((convex_Ioo (-1 : ℝ) 1).linear_preimage f₂).inter
      ((convex_Ioo (-1 : ℝ) 1).linear_preimage f₃))
  have heq : thinDomain δ = f₁ ⁻¹' Set.Ioo (-δ) δ ∩
      (f₂ ⁻¹' Set.Ioo (-1 : ℝ) 1 ∩ f₃ ⁻¹' Set.Ioo (-1 : ℝ) 1) := by
    ext x
    change (|x 0 - x 1| < δ ∧ |x 0 + x 1| < 1 ∧ |x 2| < 1) ↔
      ((-δ < x 0 - x 1 ∧ x 0 - x 1 < δ) ∧
      ((-1 < x 0 + x 1 ∧ x 0 + x 1 < 1) ∧ (-1 < x 2 ∧ x 2 < 1)))
    simp only [abs_lt]
  rw [heq]
  exact hc

/-- Every closed-prism point is a limit of points of the open prism. -/
theorem closedThinDomain_subset_closure_thinDomain {δ : ℝ} (hδ : 0 < δ) :
    closedThinDomain δ ⊆ closure (thinDomain δ) := by
  intro x hx
  have h1 : (1 : ℝ) ∈ closure (Set.Ioo (0 : ℝ) 1) := by
    rw [closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)]
    simp
  have hf : Continuous (fun t : ℝ => t • x) := continuous_id.smul continuous_const
  have himage : (fun t : ℝ => t • x) '' Set.Ioo (0 : ℝ) 1 ⊆ thinDomain δ := by
    rintro _ ⟨t, ⟨ht0, ht1⟩, rfl⟩
    have hα : t * |x 0 - x 1| < δ :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_left hx.1 ht0.le) (by nlinarith)
    have hβ : t * |x 0 + x 1| < 1 :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_left hx.2.1 ht0.le) (by nlinarith)
    have hz : t * |x 2| < 1 :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_left hx.2.2 ht0.le) (by nlinarith)
    change |t * x 0 - t * x 1| < δ ∧ |t * x 0 + t * x 1| < 1 ∧ |t * x 2| < 1
    rw [← mul_sub, ← mul_add, abs_mul, abs_mul, abs_mul, abs_of_pos ht0]
    exact ⟨hα, hβ, hz⟩
  have hlim := mem_closure_image hf.continuousAt h1
  have : (1 : ℝ) • x ∈ closure (thinDomain δ) := closure_mono himage hlim
  simpa using this

/-- The closure of the open prism is the closed prism. -/
theorem closure_thinDomain_eq {δ : ℝ} (hδ : 0 < δ) :
    closure (thinDomain δ) = closedThinDomain δ :=
  Set.Subset.antisymm (closure_thinDomain_subset_closedThinDomain δ)
    (closedThinDomain_subset_closure_thinDomain hδ)

/-- Each point of a set belongs to its ℓ∞ Pareto hull. -/
theorem subset_linfParetoHull {d : ℕ} (A : Set (HigherDim.Space d)) :
    A ⊆ HigherDim.paretoHull HigherDim.linfNorm A := by
  intro x hx y hy
  refine ⟨x, hx, ?_⟩
  have hne : WithLp.ofLp (x - y) ≠ 0 := by
    intro h
    apply hy
    ext i
    have hi := congrFun h i
    exact (sub_eq_zero.mp (by simpa using hi)).symm
  change ‖WithLp.ofLp (x - x)‖ < ‖WithLp.ofLp (x - y)‖
  simpa only [sub_self, WithLp.ofLp_zero, norm_zero] using norm_pos_iff.mpr hne

/-- The open prism is open in the Euclidean topology. -/
theorem isOpen_thinDomain (δ : ℝ) : IsOpen (thinDomain δ) := by
  have hc (i : Fin 3) : Continuous (fun x : Space3 => x i) :=
    PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i
  exact (isOpen_lt ((hc 0).sub (hc 1)).abs continuous_const).inter
    ((isOpen_lt ((hc 0).add (hc 1)).abs continuous_const).inter
      (isOpen_lt (hc 2).abs continuous_const))

/-- The closure of the thin prism is exactly its ℓ∞ Pareto hull. -/
theorem paretoHull_closure_thinDomain {δ : ℝ} (hδ : 0 < δ) :
    HigherDim.paretoHull HigherDim.linfNorm (closure (thinDomain δ)) =
      closure (thinDomain δ) := by
  apply Set.Subset.antisymm
  · rw [closure_thinDomain_eq hδ]
    exact paretoHull_subset_closedThinDomain hδ.le (Set.Subset.refl _)
  · exact subset_linfParetoHull _

/-- Every positive-width thin prism is ℓ∞ Pareto efficient. -/
theorem thinDomain_paretoEfficient {δ : ℝ} (hδ : 0 < δ) :
    HigherDim.IsParetoEfficient HigherDim.linfNorm (thinDomain δ) := by
  rw [HigherDim.IsParetoEfficient, paretoHull_closure_thinDomain hδ]
  have hnonempty : (interior (thinDomain δ)).Nonempty := by
    refine ⟨0, ?_⟩
    rw [(isOpen_thinDomain δ).interior_eq]
    simp [thinDomain, hδ]
  rw [(thinDomain_convex δ).interior_closure_eq_interior_of_nonempty_interior hnonempty,
    (isOpen_thinDomain δ).interior_eq]

end ParetoPeeling.Thm81
