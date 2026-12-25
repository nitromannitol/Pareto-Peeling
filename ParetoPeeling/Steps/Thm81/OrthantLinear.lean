import ParetoPeeling.Steps.Thm81.OrthantEmbedding

/-! Linear change of coordinates for signed-cone chains. -/

namespace ParetoPeeling.HigherDim

/-- The signed-cone orthant map as a linear endomorphism. -/
noncomputable def signedConeOrthantLinear {d : ℕ} (k : Fin d) (s : Bool) :
    Space d →ₗ[ℝ] Space d where
  toFun x := WithLp.toLp 2 (signedConeOrthantMap k s x)
  map_add' x y := by
    apply PiLp.ext
    intro j
    change signedConeOrthantMap k s (x + y) j =
      signedConeOrthantMap k s x j + signedConeOrthantMap k s y j
    simp only [signedConeOrthantMap, PiLp.add_apply]
    cases s <;> simp <;> split_ifs <;> ring
  map_smul' c x := by
    apply PiLp.ext
    intro j
    change signedConeOrthantMap k s (c • x) j = c * signedConeOrthantMap k s x j
    simp only [signedConeOrthantMap, PiLp.smul_apply, smul_eq_mul]
    cases s <;> simp <;> split_ifs <;> ring

/-- The cone-coordinate linear map is injective. -/
theorem signedConeOrthantLinear_injective {d : ℕ} (k : Fin d) (s : Bool) :
    Function.Injective (signedConeOrthantLinear k s) := by
  intro x y h
  apply signedConeOrthantMap_injective k s
  funext j
  exact congrArg (fun z : Space d => z j) h

/-- The cone-coordinate linear map is invertible. -/
noncomputable def signedConeOrthantEquiv {d : ℕ} (k : Fin d) (s : Bool) :
    Space d ≃ₗ[ℝ] Space d :=
  LinearEquiv.ofBijective (signedConeOrthantLinear k s)
    ⟨signedConeOrthantLinear_injective k s,
      LinearMap.injective_iff_surjective.mp (signedConeOrthantLinear_injective k s)⟩

/-- A signed-cone interval maps inside the rectangle with opposite corners
zero and the image of its endpoint. -/
theorem signedConeOrthantMap_interval_subset {d : ℕ} (k : Fin d) (s : Bool)
    (q : Space d) :
    signedConeOrthantMap k s '' coneInterval (linfCone k s) q ⊆
      Set.Icc 0 (signedConeOrthantMap k s q) := by
  rintro z ⟨x, hx, rfl⟩
  constructor
  · intro j
    exact signedConeOrthantMap_nonneg k s hx.1 j
  · exact signedConeOrthantMap_monotone k s hx.2

/-- The signed-cone chain height is bounded by the coordinatewise chain
height of its image. -/
theorem coneLongestChain_le_orthant_chainHeight {d : ℕ} (k : Fin d) (s : Bool)
    (A : Set (Space d)) :
    coneLongestChain (linfCone k s) A ≤
      (signedConeOrthantMap k s '' A).chainHeight (· ≤ ·) := by
  rw [coneLongestChain_eq_chainHeight, Set.chainHeight_eq_iSup]
  apply iSup_le
  intro C
  have hc : IsChain (· ≤ ·) (signedConeOrthantMap k s '' C.val) :=
    C.property.2.image_of_map_rel _ _ _
      (fun _ _ h => signedConeOrthantMap_monotone k s h)
  have hsub : signedConeOrthantMap k s '' C.val ⊆ signedConeOrthantMap k s '' A :=
    Set.image_mono C.property.1
  rw [← (signedConeOrthantMap_injective k s).encard_image C.val]
  exact Set.encard_le_chainHeight_of_isChain _ _ hsub hc

end ParetoPeeling.HigherDim
