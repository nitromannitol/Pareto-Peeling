import ParetoPeeling.Proofs.Thm81.ComparisonHull

/-! Fixed strict subcones in the scaled thin-prism coordinates. -/

namespace ParetoPeeling.HigherDim

/-- The first fixed prism subcone lies in the first strict signed cone.
The two distinguished coordinates are `(δs+v)/2` and `(v-δs)/2`. -/
theorem prism_first_strictCone {d : ℕ} (i j : Fin d)
    (x : Space d) (δ s v : ℝ) (hδ : 0 < δ) (hs : 0 < s)
    (hxi : 2 * x i = δ * s + v) (hxj : 2 * x j = v - δ * s)
    (hv : 0 < v) (hother : ∀ k, k ≠ i → k ≠ j → 2 * |x k| < v) :
    x ∈ strictCone i true := by
  have hprod : 0 < δ * s := mul_pos hδ hs
  change 0 < x i ∧ ∀ k, k ≠ i → |x k| < x i
  constructor
  · linarith
  · intro k hki
    by_cases hkj : k = j
    · subst k
      rw [abs_lt]
      constructor <;> linarith
    · have h := hother k hki hkj
      linarith

/-- The second fixed prism subcone lies in the second strict signed cone. -/
theorem prism_second_strictCone {d : ℕ} (i j : Fin d)
    (x : Space d) (δ s v : ℝ) (hδ : 0 < δ) (hs : s < 0)
    (hxi : 2 * x i = δ * s + v) (hxj : 2 * x j = v - δ * s)
    (hv : 0 < v) (hother : ∀ k, k ≠ i → k ≠ j → 2 * |x k| < v) :
    x ∈ strictCone j true := by
  have hprod : δ * s < 0 := mul_neg_of_pos_of_neg hδ hs
  change 0 < x j ∧ ∀ k, k ≠ j → |x k| < x j
  constructor
  · linarith
  · intro k hkj
    by_cases hki : k = i
    · subst k
      rw [abs_lt]
      constructor <;> linarith
    · have h := hother k hki hkj
      linarith

/-- Every other fixed prism subcone lies in its corresponding strict cone. -/
theorem prism_other_strictCone {d : ℕ} (i j k : Fin d)
    (x : Space d) (δ s v : ℝ)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hxi : 2 * x i = δ * s + v) (hxj : 2 * x j = v - δ * s)
    (hmain : |s| + |v| < 2 * x k)
    (hother : ∀ l, l ≠ k → l ≠ i → l ≠ j → |x l| < x k) :
    x ∈ strictCone k true := by
  have hδs : |δ * s| ≤ |s| := by
    rw [abs_mul, abs_of_nonneg hδ0]
    nlinarith [abs_nonneg s]
  have hcoordi : |2 * x i| < 2 * x k := by
    rw [hxi]
    have h := abs_add_le (δ * s) v
    linarith
  have hcoordj : |2 * x j| < 2 * x k := by
    rw [hxj]
    have h := abs_sub v (δ * s)
    linarith
  change 0 < x k ∧ ∀ l, l ≠ k → |x l| < x k
  constructor
  · linarith [abs_nonneg s, abs_nonneg v]
  · intro l hl
    by_cases hli : l = i
    · subst l
      rw [abs_mul] at hcoordi
      norm_num at hcoordi
      linarith
    · by_cases hlj : l = j
      · subst l
        rw [abs_mul] at hcoordj
        norm_num at hcoordj
        linarith
      · exact hother l hl hli hlj

/-- Negation exchanges the positive and negative strict signed cones. -/
theorem neg_mem_strictCone_false_iff {d : ℕ} (k : Fin d) (x : Space d) :
    -x ∈ strictCone k false ↔ x ∈ strictCone k true := by
  simp [strictCone, signedCoord]

/-- A cell near the outer first prism vertex has strict fixed-cone margin
above every point in the thickened inner vertex polytope. -/
theorem prism_first_witness_margin {ι : Type*} (r R ε s₀ s₁ v₀ v₁ : ℝ)
    (w z : ι → ℝ) (hε : 0 ≤ ε) (hgap : r + 4 * ε < R)
    (hs₀ : |s₀| ≤ r + ε) (hs₁ : |s₁ - R| ≤ ε)
    (hv₁ : |v₁ - 2 * R| ≤ ε) (hv₀bound : |v₀| ≤ 2 * r + 3 * ε)
    (hinner : ∀ k, |v₀| + 2 * |w k| ≤ 2 * r + 3 * ε)
    (houter : ∀ k, |z k| ≤ ε) :
    0 < s₁ - s₀ ∧ 0 < v₁ - v₀ ∧
      ∀ k, 2 * |z k - w k| < v₁ - v₀ := by
  have hs₀' := abs_le.mp hs₀
  have hs₁' := abs_le.mp hs₁
  have hv₁' := abs_le.mp hv₁
  have hv₀ := le_abs_self v₀
  constructor
  · linarith
  constructor
  · linarith
  · intro k
    have hin := hinner k
    have hout := houter k
    have habs : |z k - w k| ≤ |z k| + |w k| := abs_sub _ _
    linarith

/-- Matching signs on two radial cells control their longitudinal separation. -/
theorem prism_matching_sign_separation (t : Bool) (r R ε s₀ s₁ : ℝ)
    (hrR : r ≤ R) (hs₀ : |s₀ - boolSgn t * r| ≤ ε)
    (hs₁ : |s₁ - boolSgn t * R| ≤ ε) :
    |s₁ - s₀| ≤ R - r + 2 * ε := by
  have heq : s₁ - s₀ = (s₁ - boolSgn t * R) +
      boolSgn t * (R - r) - (s₀ - boolSgn t * r) := by ring
  have h₁ := abs_sub ((s₁ - boolSgn t * R) + boolSgn t * (R - r))
    (s₀ - boolSgn t * r)
  have h₂ := abs_add_le (s₁ - boolSgn t * R) (boolSgn t * (R - r))
  rw [heq]
  rw [abs_mul, boolSgn_abs, one_mul, abs_of_nonneg (sub_nonneg.mpr hrR)] at h₂
  linarith

/-- A matching outer transverse vertex supplies the remaining fixed-cone
margin, uniformly for all points in the thickened inner polytope. -/
theorem prism_other_witness_margin {ι : Type*} (k : ι) (r R ε s₀ s₁ v₀ v₁ : ℝ)
    (w z : ι → ℝ) (hgap : r + 8 * ε < R)
    (hs : |s₁ - s₀| ≤ R - r + 2 * ε) (hv : |v₁| ≤ ε)
    (hz : |z k - R| ≤ ε)
    (hinner : |v₀| + 2 * |w k| ≤ 2 * r + 3 * ε)
    (hpair : ∀ l, l ≠ k → |w k| + |w l| ≤ r + 2 * ε)
    (houter : ∀ l, l ≠ k → |z l| ≤ ε) :
    |s₁ - s₀| + |v₁ - v₀| < 2 * (z k - w k) ∧
      ∀ l, l ≠ k → |z l - w l| < z k - w k := by
  have hz' := abs_le.mp hz
  have hvdiff : |v₁ - v₀| ≤ |v₁| + |v₀| := abs_sub _ _
  have hw := le_abs_self (w k)
  constructor
  · linarith
  · intro l hl
    have hlpair := hpair l hl
    have hlouter := houter l hl
    have hldiff : |z l - w l| ≤ |z l| + |w l| := abs_sub _ _
    linarith

end ParetoPeeling.HigherDim
