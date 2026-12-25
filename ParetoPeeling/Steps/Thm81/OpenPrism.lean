import ParetoPeeling.Steps.Thm81.PrismLinear

/-! Open normalized prisms in physical coordinates. -/

open Set

namespace ParetoPeeling.HigherDim

/-- The physical prism obtained by translating a normalized coordinate box. -/
def openPrism {d : ℕ} (i j : Fin d) (a : Space d) (δ R : ℝ) : Set (Space d) :=
  (fun z : Space d => a + prismLinear i j δ z) '' {z | ∀ k, |z k| < R}

/-- A normalized open prism is open for nonzero thin scale. -/
theorem isOpen_openPrism {d : ℕ} (i j : Fin d) (hji : j ≠ i)
    (a : Space d) (δ R : ℝ) (hδ : δ ≠ 0) : IsOpen (openPrism i j a δ R) := by
  have hbox : IsOpen {z : Space d | ∀ k, |z k| < R} := by
    have heq : {z : Space d | ∀ k, |z k| < R} = ⋂ k : Fin d, {z | |z k| < R} := by
      ext z; simp
    rw [heq]
    exact isOpen_iInter_of_finite fun k =>
      isOpen_lt ((PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) k).abs) continuous_const
  let e := (prismEquiv i j hji δ hδ).toContinuousLinearEquiv.toHomeomorph
  have himg : IsOpen ((prismLinear i j δ) '' {z : Space d | ∀ k, |z k| < R}) := by
    simpa [e, prismEquiv] using e.isOpenMap _ hbox
  have heq : openPrism i j a δ R = (fun z : Space d => a + z) ''
      ((prismLinear i j δ) '' {z : Space d | ∀ k, |z k| < R}) := by
    ext z
    simp [openPrism, Set.image_image]
  rw [heq]
  exact isOpenMap_add_left a _ himg

/-- Every normalized point of the box belongs to its physical prism. -/
theorem mem_openPrism {d : ℕ} (i j : Fin d) (a : Space d) (δ R : ℝ)
    {z : Space d} (hz : ∀ k, |z k| < R) : a + prismLinear i j δ z ∈ openPrism i j a δ R :=
  ⟨z, hz, rfl⟩

end ParetoPeeling.HigherDim
