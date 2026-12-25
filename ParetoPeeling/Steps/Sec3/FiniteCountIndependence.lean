import ParetoPeeling.Steps.Sec3.FiniteConfigurationIndependence
import ParetoPeeling.Steps.Sec3.FiniteConfigurationCells

/-! # Independence from disjoint count cells

Two finite point configurations are independent when their disjoint
Boolean-cell counts are jointly independent.
-/

open Set MeasureTheory ProbabilityTheory
namespace ParetoPeeling

/-- Two finite subvectors of a jointly independent family are independent. -/
theorem iIndepFun.indepFun_sum_vectors
    {Ω ι κ : Type*} [MeasurableSpace Ω] [Fintype ι] [Fintype κ]
    {P : Measure Ω} (f : ι → Ω → ℕ) (g : κ → Ω → ℕ)
    (hf : ∀ i, Measurable (f i)) (hg : ∀ j, Measurable (g j))
    (h : iIndepFun (Sum.elim f g) P) :
    IndepFun (fun ω i => f i ω) (fun ω j => g j ω) P := by
  classical
  let S : Finset (ι ⊕ κ) := Finset.univ.image Sum.inl
  let T : Finset (ι ⊕ κ) := Finset.univ.image Sum.inr
  have hST : Disjoint S T := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hy
    cases hj
  have hm (i : ι ⊕ κ) : Measurable (Sum.elim f g i) := by
    cases i with
    | inl i => exact hf i
    | inr j => exact hg j
  have hind := h.indepFun_finset S T hST hm
  have hSi (i : ι) : Sum.inl i ∈ S := Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
  have hTj (j : κ) : Sum.inr j ∈ T := Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩
  let φ : (S → ℕ) → (ι → ℕ) := fun v i => v ⟨Sum.inl i, hSi i⟩
  let ψ : (T → ℕ) → (κ → ℕ) := fun v j => v ⟨Sum.inr j, hTj j⟩
  have hφ : Measurable φ := measurable_pi_lambda _ fun i => measurable_pi_apply _
  have hψ : Measurable ψ := measurable_pi_lambda _ fun j => measurable_pi_apply _
  simpa [φ, ψ, Function.comp_def] using hind.comp hφ hψ

/-- Joint independence of Boolean-cell counts implies independence of finite
configurations. -/
theorem FinitePointConfiguration.indepFun_of_independentCellCounts
    {Ω α β : Type*} [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Ω → FinitePointConfiguration α) (G : Ω → FinitePointConfiguration β)
    (hF : Measurable F) (hG : Measurable G)
    (h : ∀ (k m : ℕ) (B : Fin k → Set α) (C : Fin m → Set β),
      (∀ i, MeasurableSet (B i)) → (∀ j, MeasurableSet (C j)) →
      iIndepFun (Sum.elim
        (fun σ ω => (F ω).count (finiteCountCell B σ))
        (fun τ ω => (G ω).count (finiteCountCell C τ))) P) : IndepFun F G P := by
  classical
  apply indepFun_of_countVectors P F G hF hG
  intro k m B C hB hC
  let X : (Fin k → Bool) → Ω → ℕ := fun σ ω => (F ω).count (finiteCountCell B σ)
  let Y : (Fin m → Bool) → Ω → ℕ := fun τ ω => (G ω).count (finiteCountCell C τ)
  have hX (σ : Fin k → Bool) : Measurable (X σ) :=
    (measurable_count (measurableSet_finiteCountCell B hB σ)).comp hF
  have hY (τ : Fin m → Bool) : Measurable (Y τ) :=
    (measurable_count (measurableSet_finiteCountCell C hC τ)).comp hG
  have hind := iIndepFun.indepFun_sum_vectors X Y hX hY (h k m B C hB hC)
  let φ : ((Fin k → Bool) → ℕ) → (Fin k → ℕ) := fun u i =>
    ∑ σ ∈ Finset.univ.filter (fun σ : Fin k → Bool => σ i = true), u σ
  let ψ : ((Fin m → Bool) → ℕ) → (Fin m → ℕ) := fun u i =>
    ∑ τ ∈ Finset.univ.filter (fun τ : Fin m → Bool => τ i = true), u τ
  have hφ : Measurable φ := measurable_pi_lambda _ fun i =>
    Finset.measurable_sum _ fun σ _ => measurable_pi_apply σ
  have hψ : Measurable ψ := measurable_pi_lambda _ fun i =>
    Finset.measurable_sum _ fun τ _ => measurable_pi_apply τ
  have hf : (fun ω i => (F ω).count (B i)) = φ ∘ (fun ω σ => X σ ω) := by
    funext ω i
    exact count_eq_sum_finiteCountCells (F ω) B i
  have hg : (fun ω i => (G ω).count (C i)) = ψ ∘ (fun ω τ => Y τ ω) := by
    funext ω i
    exact count_eq_sum_finiteCountCells (G ω) C i
  rw [hf, hg]
  exact hind.comp hφ hψ

end ParetoPeeling
