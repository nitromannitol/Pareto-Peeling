import ParetoPeeling.Steps.Thm81.PrismLinear

/-! Strict witnesses from occupied thin-prism vertex cells. -/

namespace ParetoPeeling.HigherDim

/-- A point near the outer first vertex supplies a strict first-cone witness
for any point in the thickened inner prism vertex polytope. -/
theorem prism_first_vertex_witness {d : ℕ} (i j : Fin d) (hji : j ≠ i)
    (δ r R ε : ℝ) (hδ : 0 < δ) (hε : 0 ≤ ε) (hgap : r + 4 * ε < R)
    (x y : Space d) (hxi : |x i| ≤ r + ε) (hy_i : |y i - R| ≤ ε)
    (hy_j : |y j - 2 * R| ≤ ε) (hxj : |x j| ≤ 2 * r + 3 * ε)
    (hxother : ∀ k, k ≠ i → k ≠ j → |x j| + 2 * |x k| ≤ 2 * r + 3 * ε)
    (hyother : ∀ k, k ≠ i → k ≠ j → |y k| ≤ ε) :
    prismLinear i j δ y - prismLinear i j δ x ∈ strictCone i true := by
  let T := {k : Fin d // k ≠ i ∧ k ≠ j}
  have hw := prism_first_witness_margin r R ε (x i) (y i) (x j) (y j)
    (fun k : T => x k.1) (fun k : T => y k.1) hε hgap hxi hy_i hy_j hxj
    (fun k => hxother k.1 k.2.1 k.2.2) (fun k => hyother k.1 k.2.1 k.2.2)
  rw [← map_sub]
  apply prismLinear_first_mem_strictCone i j hji δ hδ (y - x)
  · simpa using hw.1
  · simpa using hw.2.1
  · intro k hki hkj
    simpa using hw.2.2 ⟨k, hki, hkj⟩

/-- A point near the outer second vertex supplies a strict second-cone witness. -/
theorem prism_second_vertex_witness {d : ℕ} (i j : Fin d) (hji : j ≠ i)
    (δ r R ε : ℝ) (hδ : 0 < δ) (hε : 0 ≤ ε) (hgap : r + 4 * ε < R)
    (x y : Space d) (hxi : |x i| ≤ r + ε) (hy_i : |y i + R| ≤ ε)
    (hy_j : |y j - 2 * R| ≤ ε) (hxj : |x j| ≤ 2 * r + 3 * ε)
    (hxother : ∀ k, k ≠ i → k ≠ j → |x j| + 2 * |x k| ≤ 2 * r + 3 * ε)
    (hyother : ∀ k, k ≠ i → k ≠ j → |y k| ≤ ε) :
    prismLinear i j δ y - prismLinear i j δ x ∈ strictCone j true := by
  let T := {k : Fin d // k ≠ i ∧ k ≠ j}
  have hs₀ : |-x i| ≤ r + ε := by simpa using hxi
  have hs₁ : |-y i - R| ≤ ε := by
    have heq : -y i - R = -(y i + R) := by ring
    rw [heq, abs_neg]
    exact hy_i
  have hw := prism_first_witness_margin r R ε (-x i) (-y i) (x j) (y j)
    (fun k : T => x k.1) (fun k : T => y k.1) hε hgap hs₀ hs₁ hy_j hxj
    (fun k => hxother k.1 k.2.1 k.2.2) (fun k => hyother k.1 k.2.1 k.2.2)
  rw [← map_sub]
  apply prismLinear_second_mem_strictCone i j hji δ hδ (y - x)
  · simp only [PiLp.sub_apply]
    linarith [hw.1]
  · simpa using hw.2.1
  · intro k hki hkj
    simpa using hw.2.2 ⟨k, hki, hkj⟩

/-- A matching outer transverse vertex supplies a strict transverse-cone witness. -/
theorem prism_other_vertex_witness {d : ℕ} (i j k : Fin d) (hji : j ≠ i)
    (hki : k ≠ i) (hkj : k ≠ j) (δ r R ε : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hrR : r ≤ R) (hgap : r + 8 * ε < R) (t : Bool) (x y : Space d)
    (hxi : |x i - boolSgn t * r| ≤ ε) (hyi : |y i - boolSgn t * R| ≤ ε)
    (hyj : |y j| ≤ ε) (hyk : |y k - R| ≤ ε)
    (hxk : |x j| + 2 * |x k| ≤ 2 * r + 3 * ε)
    (hxother : ∀ l, l ≠ k → l ≠ i → l ≠ j → |x k| + |x l| ≤ r + 2 * ε)
    (hyother : ∀ l, l ≠ k → l ≠ i → l ≠ j → |y l| ≤ ε) :
    prismLinear i j δ y - prismLinear i j δ x ∈ strictCone k true := by
  let T := {l : Fin d // l ≠ i ∧ l ≠ j}
  let k' : T := ⟨k, hki, hkj⟩
  have hs := prism_matching_sign_separation t r R ε (x i) (y i) hrR hxi hyi
  have hw := prism_other_witness_margin k' r R ε (x i) (y i) (x j) (y j)
    (fun l : T => x l.1) (fun l : T => y l.1) hgap hs hyj hyk hxk
    (fun l hl => hxother l.1 (by intro h; apply hl; exact Subtype.ext h) l.2.1 l.2.2)
    (fun l hl => hyother l.1 (by intro h; apply hl; exact Subtype.ext h) l.2.1 l.2.2)
  rw [← map_sub]
  apply prismLinear_other_mem_strictCone i j k hji hki hkj δ hδ0 hδ1 (y - x)
  · simpa using hw.1
  · intro l hl hli hlj
    simpa using hw.2 ⟨l, hli, hlj⟩ (by intro h; apply hl; exact congrArg Subtype.val h)

/-- Reflecting a positive witness in normalized coordinates yields a negative
strict-cone witness for the original query and sample point. -/
theorem prism_reflect_vertex_witness {d : ℕ} (i j k : Fin d) (δ : ℝ) (x y : Space d)
    (h : prismLinear i j δ (-y) - prismLinear i j δ (-x) ∈ strictCone k true) :
    prismLinear i j δ y - prismLinear i j δ x ∈ strictCone k false := by
  have hh := (neg_mem_strictCone_false_iff k
    (prismLinear i j δ (-y) - prismLinear i j δ (-x))).2 h
  simpa only [map_neg, neg_sub_neg, neg_sub] using hh

end ParetoPeeling.HigherDim
