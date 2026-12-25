import ParetoPeeling.Steps.Thm81.PrismConeGeometry

/-! Linear coordinates for thin-prism witness shells. -/

namespace ParetoPeeling.HigherDim

/-- The coordinates of the normalized prism map. -/
noncomputable def prismCoords {d : ℕ} (i j : Fin d) (δ : ℝ) (x : Space d) : Fin d → ℝ :=
  fun k => if k = i then (δ * x i + x j) / 2
    else if k = j then (x j - δ * x i) / 2 else x k

/-- The normalized prism coordinates `(s,v,w)` mapped to physical coordinates. -/
noncomputable def prismLinear {d : ℕ} (i j : Fin d) (δ : ℝ) :
    Space d →ₗ[ℝ] Space d where
  toFun x := WithLp.toLp 2 (prismCoords i j δ x)
  map_add' x y := by
    apply PiLp.ext
    intro k
    change prismCoords i j δ (x + y) k = _
    simp only [prismCoords, PiLp.add_apply]
    split_ifs <;> ring
  map_smul' c x := by
    apply PiLp.ext
    intro k
    change prismCoords i j δ (c • x) k = _
    simp only [prismCoords, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> ring

@[simp] theorem prismLinear_first {d : ℕ} (i j : Fin d) (δ : ℝ) (x : Space d) :
    (prismLinear i j δ x) i = (δ * x i + x j) / 2 := by
  simp [prismLinear, prismCoords]

@[simp] theorem prismLinear_second {d : ℕ} (i j : Fin d) (hji : j ≠ i)
    (δ : ℝ) (x : Space d) :
    (prismLinear i j δ x) j = (x j - δ * x i) / 2 := by
  simp [prismLinear, prismCoords, hji]

@[simp] theorem prismLinear_other {d : ℕ} (i j k : Fin d) (hki : k ≠ i) (hkj : k ≠ j)
    (δ : ℝ) (x : Space d) : (prismLinear i j δ x) k = x k := by
  simp [prismLinear, prismCoords, hki, hkj]

/-- The prism map is injective when the transverse scale is nonzero. -/
theorem prismLinear_injective {d : ℕ} (i j : Fin d) (hji : j ≠ i)
    (δ : ℝ) (hδ : δ ≠ 0) : Function.Injective (prismLinear i j δ) := by
  intro x y hxy
  have hi := congrArg (fun z : Space d => z i) hxy
  have hj := congrArg (fun z : Space d => z j) hxy
  simp only [prismLinear_first, prismLinear_second i j hji] at hi hj
  have hi' : x i = y i := by
    have hprod : δ * (x i - y i) = 0 := by linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_left hδ)
  have hj' : x j = y j := by rw [hi'] at hi; linarith
  apply PiLp.ext
  intro k
  by_cases hki : k = i
  · simpa [hki] using hi'
  · by_cases hkj : k = j
    · simpa [hkj] using hj'
    · have hk := congrArg (fun z : Space d => z k) hxy
      simpa [prismLinear_other i j k hki hkj] using hk

/-- An invertible map from normalized coordinates to prism coordinates. -/
noncomputable def prismEquiv {d : ℕ} (i j : Fin d) (hji : j ≠ i)
    (δ : ℝ) (hδ : δ ≠ 0) : Space d ≃ₗ[ℝ] Space d :=
  LinearEquiv.ofBijective (prismLinear i j δ)
    ⟨prismLinear_injective i j hji δ hδ,
      LinearMap.injective_iff_surjective.mp (prismLinear_injective i j hji δ hδ)⟩

/-- A normalized first-subcone direction maps into the first strict cone. -/
theorem prismLinear_first_mem_strictCone {d : ℕ} (i j : Fin d) (hji : j ≠ i)
    (δ : ℝ) (hδ : 0 < δ) (x : Space d) (hs : 0 < x i) (hv : 0 < x j)
    (hother : ∀ k, k ≠ i → k ≠ j → 2 * |x k| < x j) :
    prismLinear i j δ x ∈ strictCone i true := by
  apply prism_first_strictCone i j (prismLinear i j δ x) δ (x i) (x j) hδ hs
  · rw [prismLinear_first]; ring
  · rw [prismLinear_second i j hji]; ring
  · exact hv
  · intro k hki hkj
    simpa [prismLinear_other i j k hki hkj] using hother k hki hkj

/-- A normalized second-subcone direction maps into the second strict cone. -/
theorem prismLinear_second_mem_strictCone {d : ℕ} (i j : Fin d) (hji : j ≠ i)
    (δ : ℝ) (hδ : 0 < δ) (x : Space d) (hs : x i < 0) (hv : 0 < x j)
    (hother : ∀ k, k ≠ i → k ≠ j → 2 * |x k| < x j) :
    prismLinear i j δ x ∈ strictCone j true := by
  apply prism_second_strictCone i j (prismLinear i j δ x) δ (x i) (x j) hδ hs
  · rw [prismLinear_first]; ring
  · rw [prismLinear_second i j hji]; ring
  · exact hv
  · intro k hki hkj
    simpa [prismLinear_other i j k hki hkj] using hother k hki hkj

/-- Each normalized transverse subcone maps into its physical strict cone. -/
theorem prismLinear_other_mem_strictCone {d : ℕ} (i j k : Fin d) (hji : j ≠ i)
    (hki : k ≠ i) (hkj : k ≠ j) (δ : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (x : Space d) (hmain : |x i| + |x j| < 2 * x k)
    (hother : ∀ l, l ≠ k → l ≠ i → l ≠ j → |x l| < x k) :
    prismLinear i j δ x ∈ strictCone k true := by
  apply prism_other_strictCone i j k (prismLinear i j δ x) δ (x i) (x j) hδ0 hδ1
  · rw [prismLinear_first]; ring
  · rw [prismLinear_second i j hji]; ring
  · simpa [prismLinear_other i j k hki hkj] using hmain
  · intro l hl hli hlj
    simpa [prismLinear_other i j l hli hlj, prismLinear_other i j k hki hkj] using
      hother l hl hli hlj

end ParetoPeeling.HigherDim
