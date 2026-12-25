import ParetoPeeling.Steps.Thm81.PrismShellAssembly

/-! Strict-cone witnesses for central points of normalized prisms. -/

namespace ParetoPeeling.HigherDim

/-- The positive longitudinal prism vertices see every query point in the
central normalized coordinate box. -/
theorem prismCentral_longitudinal_witnesses {d : ℕ} (i j : Fin d) (hji : j ≠ i)
    (δ h ε : ℝ) (hδ : 0 < δ) (hh : 0 < h) (hε : 0 ≤ ε)
    (hgap : 4 * ε < h) (m : ℕ) {x y z : Space d}
    (hx : ∀ k, |x k| ≤ ε)
    (hy : y ∈ prismShellCell i j h ε m true j true)
    (hz : z ∈ prismShellCell i j h ε m false j true) :
    prismLinear i j δ y - prismLinear i j δ x ∈ strictCone i true ∧
    prismLinear i j δ z - prismLinear i j δ x ∈ strictCone j true := by
  let R : ℝ := ((m : ℝ) + 1) * h
  have hR : (0 : ℝ) + 4 * ε < R := by
    have hm : 0 ≤ (m : ℝ) := Nat.cast_nonneg _
    dsimp [R]
    nlinarith
  have hxi : |x i| ≤ (0 : ℝ) + ε := by simpa using hx i
  have hxj : |x j| ≤ 2 * (0 : ℝ) + 3 * ε := by linarith [hx j]
  have hxo : ∀ k, k ≠ i → k ≠ j → |x j| + 2 * |x k| ≤ 2 * (0 : ℝ) + 3 * ε := by
    intro k _ _
    linarith [hx j, hx k]
  have hyi : |y i - R| ≤ ε := by simpa [prismShellCell, prismShellCenter, R, boolSgn] using hy i
  have hyj : |y j - 2 * R| ≤ ε := by
    simpa [prismShellCell, prismShellCenter, R, boolSgn, hji, mul_comm] using hy j
  have hyo : ∀ k, k ≠ i → k ≠ j → |y k| ≤ ε := by
    intro k hki hkj
    simpa [prismShellCell, prismShellCenter, hki, hkj] using hy k
  have hzi : |z i + R| ≤ ε := by
    simpa [prismShellCell, prismShellCenter, R, boolSgn, sub_neg_eq_add] using hz i
  have hzj : |z j - 2 * R| ≤ ε := by
    simpa [prismShellCell, prismShellCenter, R, boolSgn, hji, mul_comm] using hz j
  have hzo : ∀ k, k ≠ i → k ≠ j → |z k| ≤ ε := by
    intro k hki hkj
    simpa [prismShellCell, prismShellCenter, hki, hkj] using hz k
  exact ⟨prism_first_vertex_witness i j hji δ 0 R ε hδ hε hR x y hxi hyi hyj hxj hxo hyo,
    prism_second_vertex_witness i j hji δ 0 R ε hδ hε hR x z hxi hzi hzj hxj hxo hzo⟩

/-- A positive transverse vertex sees every central normalized query. -/
theorem prismCentral_transverse_witness {d : ℕ} (i j k : Fin d)
    (hji : j ≠ i) (hki : k ≠ i) (hkj : k ≠ j) (δ h ε : ℝ)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hh : 0 < h) (hε : 0 ≤ ε)
    (hgap : 8 * ε < h) (m : ℕ) (t : Bool) {x y : Space d}
    (hx : ∀ l, |x l| ≤ ε) (hy : y ∈ prismShellCell i j h ε m t k true) :
    prismLinear i j δ y - prismLinear i j δ x ∈ strictCone k true := by
  let R : ℝ := ((m : ℝ) + 1) * h
  have hR : (0 : ℝ) + 8 * ε < R := by
    have hm : 0 ≤ (m : ℝ) := Nat.cast_nonneg _
    dsimp [R]
    nlinarith
  have hyi : |y i - boolSgn t * R| ≤ ε := by
    simpa [prismShellCell, prismShellCenter, R, mul_comm] using hy i
  have hyj : |y j| ≤ ε := by
    simpa [prismShellCell, prismShellCenter, hji, Ne.symm hkj] using hy j
  have hyk : |y k - R| ≤ ε := by
    simpa [prismShellCell, prismShellCenter, R, hki, hkj, boolSgn] using hy k
  have hyo : ∀ l, l ≠ k → l ≠ i → l ≠ j → |y l| ≤ ε := by
    intro l hlk hli _
    simpa [prismShellCell, prismShellCenter, hli, hlk] using hy l
  apply prism_other_vertex_witness i j k hji hki hkj δ 0 R ε hδ0 hδ1 (by linarith) hR t x y
  · simpa using hx i
  · exact hyi
  · exact hyj
  · exact hyk
  · linarith [hx j, hx k]
  · intro l _ _ _
    linarith [hx k, hx l]
  · exact hyo

/-- Reflection gives both negative longitudinal witnesses for a central query. -/
theorem prismCentral_negative_longitudinal_witnesses {d : ℕ} (i j : Fin d) (hji : j ≠ i)
    (δ h ε : ℝ) (hδ : 0 < δ) (hh : 0 < h) (hε : 0 ≤ ε)
    (hgap : 4 * ε < h) (m : ℕ) {x y z : Space d}
    (hx : ∀ k, |x k| ≤ ε)
    (hy : y ∈ prismShellCell i j h ε m false j false)
    (hz : z ∈ prismShellCell i j h ε m true j false) :
    prismLinear i j δ y - prismLinear i j δ x ∈ strictCone i false ∧
    prismLinear i j δ z - prismLinear i j δ x ∈ strictCone j false := by
  have hx' : ∀ k, |(-x) k| ≤ ε := by simpa only [PiLp.neg_apply, abs_neg] using hx
  have hy' := neg_mem_prismShellCell i j h ε m false j false hy
  have hz' := neg_mem_prismShellCell i j h ε m true j false hz
  have hw := prismCentral_longitudinal_witnesses i j hji δ h ε hδ hh hε hgap m hx' hy' hz'
  exact ⟨prism_reflect_vertex_witness i j i δ x y hw.1,
    prism_reflect_vertex_witness i j j δ x z hw.2⟩

/-- A negative transverse vertex sees every central normalized query. -/
theorem prismCentral_negative_transverse_witness {d : ℕ} (i j k : Fin d)
    (hji : j ≠ i) (hki : k ≠ i) (hkj : k ≠ j) (δ h ε : ℝ)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hh : 0 < h) (hε : 0 ≤ ε)
    (hgap : 8 * ε < h) (m : ℕ) (t : Bool) {x y : Space d}
    (hx : ∀ l, |x l| ≤ ε) (hy : y ∈ prismShellCell i j h ε m t k false) :
    prismLinear i j δ y - prismLinear i j δ x ∈ strictCone k false := by
  have hx' : ∀ k, |(-x) k| ≤ ε := by simpa only [PiLp.neg_apply, abs_neg] using hx
  have hy' := neg_mem_prismShellCell i j h ε m t k false hy
  have hw := prismCentral_transverse_witness i j k hji hki hkj δ h ε hδ0 hδ1 hh hε
    hgap m (!t) hx' hy'
  exact prism_reflect_vertex_witness i j k δ x y hw

/-- A fully occupied prism shell supplies all signed-cone witnesses to every
point in the central normalized coordinate box. -/
theorem physicalPrismShell_central_witnesses {d : ℕ} (i j : Fin d) (hji : j ≠ i)
    (δ h ε : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hh : 0 < h) (hε : 0 ≤ ε)
    (hgap : 8 * ε < h) (m : ℕ) {A : Set (Space d)}
    (hocc : ∀ t a, a ≠ i → ∀ s, ∃ y ∈ prismShellCell i j h ε m t a s,
      prismLinear i j δ y ∈ A)
    {x : Space d} (hx : ∀ k, |x k| ≤ ε) :
    Thm81.HasStrictSignedConeWitnesses (A ∩ physicalPrismShell i j δ h ε m)
      (prismLinear i j δ x) := by
  have hg4 : 4 * ε < h := by linarith
  have pack : ∀ t a s y, y ∈ prismShellCell i j h ε m t a s →
      prismLinear i j δ y ∈ A → prismLinear i j δ y ∈ A ∩ physicalPrismShell i j δ h ε m := by
    intro t a s y hy hyA
    exact ⟨hyA, ⟨t, a, s, y, hy, rfl⟩⟩
  obtain ⟨yp, hyp, hypA⟩ := hocc true j hji true
  obtain ⟨zp, hzp, hzpA⟩ := hocc false j hji true
  obtain ⟨yn, hyn, hynA⟩ := hocc false j hji false
  obtain ⟨zn, hzn, hznA⟩ := hocc true j hji false
  have hp := prismCentral_longitudinal_witnesses i j hji δ h ε hδ hh hε hg4 m hx hyp hzp
  have hn := prismCentral_negative_longitudinal_witnesses i j hji δ h ε hδ hh hε hg4 m hx hyn hzn
  have hstrict (k : Fin d) (b : Bool) : ∃ y ∈ A ∩ physicalPrismShell i j δ h ε m,
      y - prismLinear i j δ x ∈ strictCone k b := by
    by_cases hki : k = i
    · subst k
      cases b
      · exact ⟨_, pack false j false yn hyn hynA, hn.1⟩
      · exact ⟨_, pack true j true yp hyp hypA, hp.1⟩
    · by_cases hkj : k = j
      · subst k
        cases b
        · exact ⟨_, pack true j false zn hzn hznA, hn.2⟩
        · exact ⟨_, pack false j true zp hzp hzpA, hp.2⟩
      · cases b
        · obtain ⟨v, hv, hvA⟩ := hocc true k hki false
          exact ⟨_, pack true k false v hv hvA,
            prismCentral_negative_transverse_witness i j k hji hki hkj δ h ε
              (le_of_lt hδ) hδ1 hh hε hgap m true hx hv⟩
        · obtain ⟨v, hv, hvA⟩ := hocc true k hki true
          exact ⟨_, pack true k true v hv hvA,
            prismCentral_transverse_witness i j k hji hki hkj δ h ε
              (le_of_lt hδ) hδ1 hh hε hgap m true hx hv⟩
  intro k
  obtain ⟨v, hv, hp'⟩ := hstrict k true
  obtain ⟨w, hw, hn'⟩ := hstrict k false
  exact ⟨⟨v, hv, by simpa [strictCone, signedCoord] using hp'⟩,
    ⟨w, hw, by simpa [strictCone, signedCoord] using hn'⟩⟩

/-- Each occupied prism shell adds a peel layer throughout the physical image
of the central normalized coordinate box. -/
theorem card_le_heightReal_of_physicalPrismShells_on_central_box {d : ℕ}
    (i j : Fin d) (hji : j ≠ i) (δ h ε : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hh : 0 < h) (hε : 0 ≤ ε) (hgap : 8 * ε < h)
    {A : Set (Space d)} (hA : A.Finite) (G : Finset ℕ)
    (hocc : ∀ m ∈ G, ∀ t a, a ≠ i → ∀ s,
      ∃ y ∈ prismShellCell i j h ε m t a s, prismLinear i j δ y ∈ A) :
    ∀ x : Space d, (∀ k, |x k| ≤ ε) →
      (G.card : ℝ) ≤ heightReal linfNorm A (prismLinear i j δ x) := by
  let Q : Set (Space d) := {z | ∃ x : Space d, (∀ k, |x k| ≤ ε) ∧ prismLinear i j δ x = z}
  have hbound := card_le_heightReal_of_ordered_shells i hA G (physicalPrismShell i j δ h ε) Q
    (by
      intro ℓ m _ hm hlt x hx
      exact physicalPrismShell_witnesses i j hji δ h ε hδ hδ1 hh hε hgap hlt (hocc m hm) hx)
    (by
      intro m hm z hz
      obtain ⟨x, hx, rfl⟩ := hz
      exact physicalPrismShell_central_witnesses i j hji δ h ε hδ hδ1 hh hε hgap m (hocc m hm) hx)
  intro x hx
  exact hbound _ ⟨x, hx, rfl⟩

end ParetoPeeling.HigherDim
