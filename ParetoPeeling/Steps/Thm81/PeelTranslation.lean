import ParetoPeeling.Proofs.Thm81.ComparisonInfConvFW

/-! Translation equivariance of higher-dimensional peeling. -/

open Set

namespace ParetoPeeling.HigherDim

/-- Every peel translates along with its underlying cloud. -/
theorem peel_linf_translate {d : ℕ} (A : Set (Space d)) (q : Space d) (k : ℕ) :
    peel linfNorm ((fun z => z - q) '' A) k =
      (fun z => z - q) '' peel linfNorm A k := by
  induction k with
  | zero =>
      simp only [peel]
      ext x
      simp only [mem_univ, mem_image]
      constructor
      · intro _
        exact ⟨x + q, trivial, by abel⟩
      · intro _
        trivial
  | succ k ih =>
      have hinter (S : Set (Space d)) : interior ((fun z => z - q) '' S) =
          (fun z => z - q) '' interior S := by
        exact ((Homeomorph.subRight q).image_interior S).symm
      have hinj : Function.Injective (fun z : Space d => z - q) := by
        intro a b hab
        have h := congrArg (fun z : Space d => z + q) hab
        simpa using h
      rw [peel, peel, ih, hinter, ← Set.image_inter hinj, paretoHull_translate_eq]

/-- The peeling height is unchanged by translating both cloud and query. -/
theorem height_linf_translate {d : ℕ} (A : Set (Space d)) (q x : Space d) :
    height linfNorm ((fun z => z - q) '' A) (x - q) = height linfNorm A x := by
  unfold height
  congr 1
  ext k
  simp only [mem_setOf_eq]
  have hinter (S : Set (Space d)) : interior ((fun z => z - q) '' S) =
      (fun z => z - q) '' interior S := by
    exact ((Homeomorph.subRight q).image_interior S).symm
  rw [peel_linf_translate, hinter]
  constructor
  · rintro ⟨hk, y, hy, heq⟩
    have h := congrArg (fun z : Space d => z + q) heq
    have hyx : y = x := by simpa using h
    exact ⟨hk, hyx ▸ hy⟩
  · rintro ⟨hk, hx⟩
    exact ⟨hk, x, hx, rfl⟩

/-- Real-valued peeling heights are translation invariant. -/
theorem heightReal_linf_translate {d : ℕ} (A : Set (Space d)) (q x : Space d) :
    heightReal linfNorm ((fun z => z - q) '' A) (x - q) = heightReal linfNorm A x := by
  simp only [heightReal, height_linf_translate]

end ParetoPeeling.HigherDim
