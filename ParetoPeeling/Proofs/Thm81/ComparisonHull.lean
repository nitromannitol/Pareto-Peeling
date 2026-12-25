import ParetoPeeling.Statements.Thm81Replacement

/-! # Hull sufficiency and cone witnesses for the Theorem 8.1 comparison

* `strictCone k s`: the open strict signed cone `{x | 0 < c ∧ ∀ j ≠ k, |x j| < c}` with
  `c = signedCoord k s x`; it is open and contained in `linfCone k s`.
* The hull lemma: if every signed cone contains a
  point of `A` strictly from `x`, then `x` lies in the interior of the Pareto hull of `A`.
* Cone witnesses (proof of the decrease lemma): if `G` is strictly
  negative on `linfCone k s \ {0}`, every other signed cone contains a point of its strict
  cone pairing strictly positively with `G`. -/

open Filter Set
open scoped InnerProductSpace Topology

namespace ParetoPeeling.HigherDim

/-- The sign `+1` for `true` and `-1` for `false`. -/
def boolSgn (s : Bool) : ℝ := if s then 1 else -1

/-- The signed coordinate of `x` for the cone `(k, s)`: `x k` if `s`, `-x k` otherwise. -/
def signedCoord {d : ℕ} (k : Fin d) (s : Bool) (x : Space d) : ℝ :=
  if s then x k else -x k

/-- The open strict signed cone of `(k, s)`. -/
def strictCone {d : ℕ} (k : Fin d) (s : Bool) : Set (Space d) :=
  {x | 0 < signedCoord k s x ∧ ∀ j, j ≠ k → |x j| < signedCoord k s x}

theorem signedCoord_true {d : ℕ} (k : Fin d) (x : Space d) : signedCoord k true x = x k := rfl

theorem signedCoord_false {d : ℕ} (k : Fin d) (x : Space d) :
    signedCoord k false x = -x k := rfl

theorem boolSgn_mul_self (s : Bool) : boolSgn s * boolSgn s = 1 := by
  cases s <;> simp [boolSgn]

theorem boolSgn_abs (s : Bool) : |boolSgn s| = 1 := by
  cases s <;> simp [boolSgn]

theorem boolSgn_not (s : Bool) : boolSgn (!s) = -boolSgn s := by
  cases s <;> simp [boolSgn]

theorem signedCoord_eq_boolSgn {d : ℕ} (k : Fin d) (s : Bool) (x : Space d) :
    signedCoord k s x = boolSgn s * x k := by
  unfold signedCoord boolSgn
  cases s <;> simp

theorem abs_coord_le_linfNorm {d : ℕ} (x : Space d) (k : Fin d) : |x k| ≤ linfNorm x := by
  have h := norm_le_pi_norm (WithLp.ofLp x) k
  simpa [linfNorm, Real.norm_eq_abs] using h

theorem linfNorm_le_of_abs_le {d : ℕ} {x : Space d} {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ k, |x k| ≤ M) : linfNorm x ≤ M := by
  have h' : ‖WithLp.ofLp x‖ ≤ M :=
    (pi_norm_le_iff_of_nonneg hM).2 fun k => by simpa [Real.norm_eq_abs] using h k
  simpa [linfNorm] using h'

theorem strictCone_isOpen {d : ℕ} (k : Fin d) (s : Bool) : IsOpen (strictCone k s) := by
  have hc : Continuous fun x : Space d => signedCoord k s x := by
    unfold signedCoord
    split_ifs
    · fun_prop
    · fun_prop
  have hcoord : ∀ j : Fin d, Continuous fun x : Space d => x j := fun j => by fun_prop
  have hopen : ∀ j : Fin d, IsOpen {x : Space d | j ≠ k → |x j| < signedCoord k s x} := by
    intro j
    by_cases hj : j = k
    · simp [hj]
    · simp only [hj, ne_eq, not_false_eq_true, forall_const]
      exact isOpen_lt (continuous_abs.comp (hcoord j)) hc
  have hset : strictCone k s =
      {x : Space d | 0 < signedCoord k s x} ∩
        ⋂ j : Fin d, {x : Space d | j ≠ k → |x j| < signedCoord k s x} := by
    ext x
    simp [strictCone]
  rw [hset]
  exact (isOpen_lt continuous_const hc).inter (isOpen_iInter_of_finite hopen)

theorem signedCoord_le_linfNorm {d : ℕ} (k : Fin d) (s : Bool) (v : Space d) :
    signedCoord k s v ≤ linfNorm v := by
  unfold signedCoord
  split_ifs
  · exact le_trans (le_abs_self _) (abs_coord_le_linfNorm v k)
  · exact le_trans (neg_le_abs _) (abs_coord_le_linfNorm v k)

theorem signedCoord_sub {d : ℕ} (k : Fin d) (s : Bool) (x y : Space d) :
    signedCoord k s (x - y) = signedCoord k s x - signedCoord k s y := by
  unfold signedCoord
  split_ifs
  · simp only [PiLp.sub_apply]
  · simp only [PiLp.sub_apply]
    ring

theorem linfNorm_eq_signedCoord_of_strict {d : ℕ} {k : Fin d} {s : Bool} {u : Space d}
    (hu : u ∈ strictCone k s) : linfNorm u = signedCoord k s u := by
  obtain ⟨hpos, hj⟩ := hu
  have hk : |u k| = signedCoord k s u := by
    unfold signedCoord at hpos ⊢
    split_ifs at hpos ⊢
    · exact abs_of_pos hpos
    · exact abs_of_neg (by linarith)
  refine le_antisymm (linfNorm_le_of_abs_le hpos.le fun j => ?_)
    (by rw [← hk]; exact abs_coord_le_linfNorm u k)
  by_cases hjk : j = k
  · rw [hjk, hk]
  · exact (hj j hjk).le

theorem linfNorm_lt_sub_of_strict {d : ℕ} {k : Fin d} {s : Bool} {u w : Space d}
    (hu : u ∈ strictCone k s) (hw : signedCoord k s w < 0) :
    linfNorm u < linfNorm (u - w) := by
  have h1 := linfNorm_eq_signedCoord_of_strict hu
  have h2 := signedCoord_sub k s u w
  have h3 := signedCoord_le_linfNorm k s (u - w)
  rw [h1]
  linarith

theorem exists_signedCoord_neg {d : ℕ} (w : Space d) (k : Fin d) (hk : w k ≠ 0) :
    ∃ s : Bool, signedCoord k s w < 0 := by
  rcases lt_or_gt_of_ne hk with h | h
  · exact ⟨true, by rw [signedCoord_true]; exact h⟩
  · exact ⟨false, by rw [signedCoord_false]; linarith⟩

/-- Strict witnesses in every signed cone put the point in the interior of the hull (the
sufficiency half of the hull lemma; no finiteness is needed). -/
theorem mem_interior_paretoHull_of_strict {d : ℕ} {A : Set (Space d)} {x : Space d}
    (h : ∀ ks : Fin d × Bool, ∃ a ∈ A, a - x ∈ strictCone ks.1 ks.2) :
    x ∈ interior (paretoHull linfNorm A) := by
  choose a haA hax using h
  have hNopen : IsOpen (⋂ ks : Fin d × Bool,
      (fun x' : Space d => a ks - x') ⁻¹' strictCone ks.1 ks.2) :=
    isOpen_iInter_of_finite fun ks => (strictCone_isOpen ks.1 ks.2).preimage (by fun_prop)
  have hxN : x ∈ ⋂ ks : Fin d × Bool, (fun x' : Space d => a ks - x') ⁻¹' strictCone ks.1 ks.2 :=
    mem_iInter.2 fun ks => hax ks
  refine interior_maximal (fun x' hx' => ?_) hNopen hxN
  have hx'' : ∀ ks : Fin d × Bool, a ks - x' ∈ strictCone ks.1 ks.2 :=
    fun ks => mem_iInter.1 hx' ks
  intro y hyx
  have hw : y - x' ≠ 0 := sub_ne_zero.2 hyx
  obtain ⟨k, hk⟩ : ∃ k, (y - x') k ≠ 0 := by
    by_contra hcon
    apply hw
    ext k
    by_contra hk
    exact hcon ⟨k, by simpa using hk⟩
  obtain ⟨s, hs⟩ := exists_signedCoord_neg (y - x') k hk
  refine ⟨a (k, s), haA (k, s), ?_⟩
  have heq : a (k, s) - y = (a (k, s) - x') - (y - x') := by abel
  rw [heq]
  exact linfNorm_lt_sub_of_strict (hx'' (k, s)) hs

theorem boolSgn_mul_eq_neg_abs (s : Bool) {x : ℝ} (hx : boolSgn s * x < 0) :
    boolSgn s * x = -|x| := by
  have h1 : |boolSgn s * x| = |x| := by rw [abs_mul, boolSgn_abs, one_mul]
  have h2 : boolSgn s * x = -|boolSgn s * x| := by rw [abs_of_neg hx, neg_neg]
  rw [h2, h1]

theorem mul_sign_eq_abs (x : ℝ) : x * (if 0 ≤ x then 1 else -1) = |x| := by
  split_ifs with h
  · rw [mul_one, abs_of_nonneg h]
  · rw [mul_neg_one, abs_of_neg (not_le.1 h)]

/-- Cone witnesses: strict negativity of `G` on `linfCone kk ss \ {0}` gives, in every other
signed cone, a point of the strict cone pairing strictly positively with `G`. -/
theorem exists_strict_witness_of_neg {d : ℕ} {G : Space d} {kk : Fin d} {ss : Bool}
    (hneg : ∀ q ∈ linfCone kk ss, q ≠ 0 → ⟪G, q⟫_ℝ < 0)
    (ks : Fin d × Bool) (hne : ks ≠ (kk, ss)) :
    ∃ v ∈ strictCone ks.1 ks.2, 0 < ⟪G, v⟫_ℝ := by
  obtain ⟨j, τ⟩ := ks
  by_cases hj : j = kk
  · subst hj
    have hτ : τ ≠ ss := fun h => hne (by rw [h])
    have hτ' : boolSgn τ = -boolSgn ss := by
      rw [← boolSgn_not]
      congr 1
      revert hτ
      cases τ <;> cases ss <;> simp
    set w : Space d := EuclideanSpace.single j (boolSgn ss) with hwdef
    have hwj : w j = boolSgn ss := by simp [hwdef]
    have hwi : ∀ i, i ≠ j → w i = 0 := fun i hi => by simp [hwdef, hi]
    have hwlin : linfNorm w = 1 := by
      apply le_antisymm
      · apply linfNorm_le_of_abs_le zero_le_one
        intro i
        by_cases hi : i = j
        · rw [hi, hwj, boolSgn_abs]
        · rw [hwi i hi, abs_zero]
          exact zero_le_one
      · have h := abs_coord_le_linfNorm w j
        rwa [hwj, boolSgn_abs] at h
    have hwcone : w ∈ linfCone j ss := by
      show signedCoord j ss w = linfNorm w
      rw [signedCoord_eq_boolSgn, hwj, boolSgn_mul_self, hwlin]
    have hwne : w ≠ 0 := by
      intro h
      have h1 : w j = 0 := by rw [h]; rfl
      rw [hwj] at h1
      have h2 := boolSgn_abs ss
      rw [h1, abs_zero] at h2
      norm_num at h2
    have hGw : ⟪G, w⟫_ℝ < 0 := hneg w hwcone hwne
    have hc : signedCoord j τ (-w) = 1 := by
      rw [signedCoord_eq_boolSgn, PiLp.neg_apply, hwj, hτ']
      nlinarith [boolSgn_mul_self ss]
    refine ⟨-w, ⟨?_, fun i hi => ?_⟩, ?_⟩
    · rw [hc]
      norm_num
    · rw [hc, PiLp.neg_apply, hwi i hi, neg_zero, abs_zero]
      norm_num
    · rw [inner_neg_right]
      linarith
  · let sv : Fin d → ℝ := fun i => if i = kk then boolSgn ss else if 0 ≤ G i then 1 else -1
    have hsvkk' : sv kk = boolSgn ss := by simp [sv]
    have hsv_abs : ∀ i, |sv i| = 1 := by
      intro i
      simp only [sv]
      split_ifs
      · exact boolSgn_abs ss
      · simp
      · simp
    let wv : Space d := WithLp.toLp 2 sv
    have hwv : ∀ i, wv i = sv i := fun i => by simp [wv]
    have hwvlin : linfNorm wv = 1 := by
      apply le_antisymm
      · apply linfNorm_le_of_abs_le zero_le_one
        intro i
        rw [hwv, hsv_abs]
      · have h := abs_coord_le_linfNorm wv kk
        rwa [hwv, hsvkk', boolSgn_abs] at h
    have hwvcone : wv ∈ linfCone kk ss := by
      show signedCoord kk ss wv = linfNorm wv
      rw [signedCoord_eq_boolSgn, hwv, hsvkk', boolSgn_mul_self, hwvlin]
    have hwvne : wv ≠ 0 := by
      intro h
      have h1 : wv kk = 0 := by rw [h]; rfl
      rw [hwv, hsvkk'] at h1
      have h2 := boolSgn_abs ss
      rw [h1, abs_zero] at h2
      norm_num at h2
    have hGwv : ⟪G, wv⟫_ℝ < 0 := hneg wv hwvcone hwvne
    have hinner : ⟪G, wv⟫_ℝ = ∑ i, G i * sv i := by
      simp [PiLp.inner_apply, hwv, mul_comm]
    have hfnonneg : ∀ i ∈ Finset.univ.erase kk, 0 ≤ G i * sv i := by
      intro i hi
      have hik : i ≠ kk := (Finset.mem_erase.1 hi).1
      simp only [sv, if_neg hik]
      rw [mul_sign_eq_abs]
      exact abs_nonneg _
    have hjmem : j ∈ Finset.univ.erase kk := Finset.mem_erase.2 ⟨hj, Finset.mem_univ j⟩
    have hsplit := Finset.add_sum_erase Finset.univ (fun i => G i * sv i) (Finset.mem_univ kk)
    have hle := Finset.single_le_sum hfnonneg hjmem
    have hGkk : G kk * sv kk = boolSgn ss * G kk := by rw [hsvkk']; ring
    have hGj : G j * sv j = |G j| := by
      simp only [sv, if_neg hj]
      exact mul_sign_eq_abs (G j)
    have hlow : boolSgn ss * G kk + |G j| < 0 := by
      rw [hinner] at hGwv
      simp only at hsplit hle
      linarith
    have hσneg : boolSgn ss * G kk < 0 := by
      have := abs_nonneg (G j)
      linarith
    have hneg_abs : boolSgn ss * G kk = -|G kk| := boolSgn_mul_eq_neg_abs ss hσneg
    have hNM : |G j| < |G kk| := by linarith
    have hMpos : 0 < |G kk| := lt_of_le_of_lt (abs_nonneg _) hNM
    obtain ⟨c, hcdef⟩ : ∃ c : ℝ, c = (|G j| + |G kk|) / (2 * |G kk|) := ⟨_, rfl⟩
    have hc0 : 0 < c := by
      rw [hcdef]
      apply div_pos
      · linarith [abs_nonneg (G j)]
      · linarith
    have hc1 : c < 1 := by
      rw [hcdef, div_lt_one (by linarith)]
      linarith
    have hcM : c * |G kk| = (|G j| + |G kk|) / 2 := by
      rw [hcdef]
      field_simp
    obtain ⟨v, hvdef⟩ : ∃ v : Space d,
        v = boolSgn τ • EuclideanSpace.single j (1 : ℝ) +
          (-(boolSgn ss) * c) • EuclideanSpace.single kk (1 : ℝ) := ⟨_, rfl⟩
    have hvj : v j = boolSgn τ := by
      rw [hvdef]
      simp [hj]
    have hvle : ∀ i, i ≠ j → |v i| ≤ c := by
      intro i hi
      have hvi : v i = (-(boolSgn ss) * c) * EuclideanSpace.single kk (1 : ℝ) i := by
        rw [hvdef]
        by_cases hik : i = kk
        · have hkj : kk ≠ j := fun h => hi (hik.trans h)
          simp [hik, hkj]
        · simp [hik, hi]
      by_cases hik : i = kk
      · rw [hvi, PiLp.single_apply, if_pos hik, mul_one, abs_mul, abs_neg,
          boolSgn_abs, one_mul, abs_of_pos hc0]
      · rw [hvi, PiLp.single_apply, if_neg hik, mul_zero, abs_zero]
        exact hc0.le
    have hsc1 : signedCoord j τ v = 1 := by
      rw [signedCoord_eq_boolSgn, hvj, boolSgn_mul_self]
    have hinner_v : ⟪G, v⟫_ℝ = boolSgn τ * G j + (-(boolSgn ss) * c) * G kk := by
      rw [hvdef, inner_add_right, real_inner_smul_right, real_inner_smul_right]
      simp [EuclideanSpace.inner_single_right]
    have hτG : -|G j| ≤ boolSgn τ * G j := by
      have := neg_abs_le (boolSgn τ * G j)
      rwa [abs_mul, boolSgn_abs, one_mul] at this
    have hσG : (-(boolSgn ss) * c) * G kk = c * |G kk| := by
      have h3 : (-(boolSgn ss) * c) * G kk = -c * (boolSgn ss * G kk) := by ring
      rw [h3, hneg_abs]
      ring
    refine ⟨v, ⟨?_, fun i hi => ?_⟩, ?_⟩
    · rw [hsc1]
      norm_num
    · rw [hsc1]
      exact lt_of_le_of_lt (hvle i hi) hc1
    · rw [hinner_v, hσG, hcM]
      linarith

end ParetoPeeling.HigherDim
