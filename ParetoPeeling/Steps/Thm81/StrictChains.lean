import ParetoPeeling.Steps.Thm81.OpenChains
import ParetoPeeling.Steps.Thm81.Integrability
import Mathlib.Data.Finset.Sort

/-! Enumeration of finite chains in a partial order. -/

open Set MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace ParetoPeeling.HigherDim

/-- A partial-order chain of length at least `n` can be enumerated in
strictly increasing order. -/
theorem exists_strictMono_of_le_chainHeight {α : Type*} [PartialOrder α]
    (A : Set α) (n : ℕ) (hn : (n : ℕ∞) ≤ A.chainHeight (· ≤ ·)) :
    ∃ x : Fin n → α, (∀ i, x i ∈ A) ∧ StrictMono x := by
  classical
  obtain ⟨C, hCA, hcard, hchain⟩ := Set.exists_isChain_of_le_chainHeight n hn
  have hfinite : C.Finite := Set.finite_of_encard_eq_coe hcard
  letI : Fintype C := hfinite.fintype
  letI : LinearOrder C := hchain.linearOrder
  have hcard' : Fintype.card C = n := by
    exact_mod_cast ((Set.coe_fintypeCard (s := C)).trans hcard)
  let e : Fin n ≃o C := Fintype.orderIsoFinOfCardEq C hcard'
  refine ⟨fun i => (e i).1, fun i => hCA (e i).2, ?_⟩
  intro i j hij
  exact e.strictMono hij

/-- The signed cone order is a partial order. -/
@[implicit_reducible]
def linfConePartialOrder {d : ℕ} (k : Fin d) (s : Bool) : PartialOrder (Space d) where
  le := ConeLE (linfCone k s)
  le_refl x := by
    change x - x ∈ linfCone k s
    simp [linfCone, linfNorm]
  le_trans x y z hxy hyz := by
    change z - x ∈ linfCone k s
    have h := linfCone_add_mem k s hxy hyz
    convert h using 1
    abel
  le_antisymm x y hxy hyx := by
    change y - x ∈ linfCone k s at hxy
    change x - y ∈ linfCone k s at hyx
    have hn : -(y - x) ∈ linfCone k s := by
      simpa only [neg_sub] using hyx
    have hz := linfCone_pointed k s (y - x) hxy hn
    exact (sub_eq_zero.mp hz).symm

/-- The origin lies on the boundary of each signed cone. -/
theorem zero_not_mem_interior_linfCone {d : ℕ} (k : Fin d) (s : Bool) :
    (0 : Space d) ∉ interior (linfCone k s) := by
  letI : Nonempty (Fin d) := ⟨k⟩
  intro hzero
  let V : Set (Space d) := interior (linfCone k s) ∩
    (fun x : Space d => -x) ⁻¹' interior (linfCone k s)
  have hV : IsOpen V := isOpen_interior.inter (isOpen_interior.preimage continuous_neg)
  have hVeq : V = {0} := by
    ext x
    constructor
    · intro hx
      exact linfCone_pointed k s x (interior_subset hx.1) (interior_subset hx.2)
    · intro hx
      have hx0 : x = 0 := by simpa using hx
      subst x
      exact ⟨hzero, by simpa using hzero⟩
  apply not_isOpen_singleton (0 : Space d)
  simpa only [hVeq] using hV

/-- If no distinct comparable points lie on a cone facet, any chain of the
given length can be enumerated as a strict cone chain. -/
theorem exists_strict_cone_chain_of_le {d n : ℕ} (k : Fin d) (s : Bool)
    (A : Set (Space d)) (hn : (n : ℕ∞) ≤ coneLongestChain (linfCone k s) A)
    (hstrict : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → ConeLE (linfCone k s) x y →
      y - x ∈ interior (linfCone k s)) :
    ∃ x : Fin n → Space d, (∀ i, x i ∈ A) ∧
      ∀ i j, i < j → x j - x i ∈ interior (linfCone k s) := by
  letI : PartialOrder (Space d) := linfConePartialOrder k s
  have hn' : (n : ℕ∞) ≤ A.chainHeight (· ≤ ·) := by
    change (n : ℕ∞) ≤ A.chainHeight (ConeLE (linfCone k s))
    rwa [← coneLongestChain_eq_chainHeight]
  obtain ⟨x, hx, hmono⟩ := exists_strictMono_of_le_chainHeight A n hn'
  refine ⟨x, hx, fun i j hij => ?_⟩
  have hlt := hmono hij
  exact hstrict (x i) (hx i) (x j) (hx j) (ne_of_lt hlt) (le_of_lt hlt)

/-- A strict cone chain gives a lower bound for the ordinary chain length,
provided that zero is not an interior cone vector. -/
theorem le_coneLongestChain_of_strict {d n : ℕ} (K A : Set (Space d))
    (hzero : (0 : Space d) ∉ interior K) (x : Fin n → Space d)
    (hx : ∀ i, x i ∈ A) (horder : ∀ i j, i < j → x j - x i ∈ interior K) :
    (n : ℕ∞) ≤ coneLongestChain K A := by
  have hinj : Function.Injective x := by
    intro i j hij
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact hzero (by simpa [hij] using horder i j h)
    · exact hzero (by simpa [hij] using horder j i h)
  have hchain : IsChain (ConeLE K) (Set.range x) := by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hne
    rcases lt_or_gt_of_ne (fun h => hne (congrArg x h)) with hij | hji
    · exact Or.inl (interior_subset (horder i j hij))
    · exact Or.inr (interior_subset (horder j i hji))
  have hsub : Set.range x ⊆ A := by
    rintro _ ⟨i, rfl⟩
    exact hx i
  have hcard : (Set.range x).encard = (n : ℕ∞) := by
    rw [← Set.image_univ, hinj.encard_image]
    simp
  rw [← hcard, coneLongestChain_eq_chainHeight]
  exact Set.encard_le_chainHeight_of_isChain A _ hsub hchain

/-- On a finite cloud with no comparable pair on a cone facet, ordinary
chain-length thresholds are exactly the strict-chain events. -/
theorem coneLongestChain_toNat_ge_iff_strict {d n : ℕ} (k : Fin d) (s : Bool)
    (A : Set (Space d)) (hfin : A.Finite) (hzero : (0 : Space d) ∉ interior (linfCone k s))
    (hstrict : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → ConeLE (linfCone k s) x y →
      y - x ∈ interior (linfCone k s)) :
    n ≤ (coneLongestChain (linfCone k s) A).toNat ↔
      ∃ x : Fin n → Space d, (∀ i, x i ∈ A) ∧
        ∀ i j, i < j → x j - x i ∈ interior (linfCone k s) := by
  have htop : coneLongestChain (linfCone k s) A ≠ ⊤ := by
    rw [coneLongestChain_eq_chainHeight]
    exact Set.chainHeight_ne_top_of_finite _ _ hfin
  constructor
  · intro hn
    apply exists_strict_cone_chain_of_le k s A ?_ hstrict
    rw [← ENat.coe_toNat htop]
    exact_mod_cast hn
  · rintro ⟨x, hx, horder⟩
    have h := le_coneLongestChain_of_strict (linfCone k s) A hzero x hx horder
    simpa using ENat.toNat_le_toNat h htop

/-- The finite-intensity cone chain length is integrable once distinct
comparable cloud points almost surely avoid cone facets. -/
theorem poisson_linf_chain_integrable_of_ae_no_facet_ties {d : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Set (Space d)}
    {μ : Measure (Space d)} (hX : IsPoissonPointProcess P X μ)
    (B : Set (Space d)) (hB : MeasurableSet B) (hfin : μ B < ∞)
    (k : Fin d) (s : Bool)
    (hties : ∀ᵐ ω ∂P, ∀ x ∈ X ω ∩ B, ∀ y ∈ X ω ∩ B,
      x ≠ y → ConeLE (linfCone k s) x y → y - x ∈ interior (linfCone k s)) :
    Integrable (fun ω => ((coneLongestChain (linfCone k s) (X ω ∩ B)).toNat : ℝ)) P := by
  apply poisson_integrable_coneLongestChain hX (linfCone k s) B hB hfin
  apply poisson_chain_aestronglyMeasurable_of_strict hX B hB hfin
  intro n
  filter_upwards [poisson_ae_finite_inter hX hB hfin, hties] with ω hfinite hstrict
  exact propext (coneLongestChain_toNat_ge_iff_strict (n := n) k s (X ω ∩ B) hfinite
    (zero_not_mem_interior_linfCone k s) hstrict)

end ParetoPeeling.HigherDim
