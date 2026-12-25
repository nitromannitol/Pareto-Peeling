import ParetoPeeling.Steps.Thm81.ActiveConeContact
import ParetoPeeling.Steps.Thm81.PoissonOpenOccupancy

/-! Robust high witnesses in nonactive signed cones. -/

open Set Filter Topology
open scoped InnerProductSpace

namespace ParetoPeeling.HigherDim

/-- A nonactive cone contains arbitrarily close strict increases of a
differentiable test function. -/
theorem exists_strict_increase_of_not_active {d : ℕ} (k : Fin d) (s : Bool)
    {ψ : Space d → ℝ} {x : Space d} (hψ : DifferentiableAt ℝ ψ x)
    {r : ℝ} (hr : 0 < r)
    (hnot : ¬ ∀ q ∈ linfCone k s, ⟪gradient ψ x, q⟫_ℝ ≤ 0) :
    ∃ y ∈ Metric.ball x r, y - x ∈ strictCone k s ∧ ψ x < ψ y := by
  by_contra h
  apply hnot
  apply derivative_nonpos_of_no_strict_cone_increase k s hψ hr
  intro y hy hc
  by_contra hle
  exact h ⟨y, hy, hc, lt_of_not_ge hle⟩

/-- A strict cone witness remains strict when both the witness and the query
vary in suitable open neighborhoods. -/
theorem exists_robust_strictCone_neighborhoods {d : ℕ} (k : Fin d) (s : Bool)
    {x y : Space d} (hy : y - x ∈ strictCone k s) :
    ∃ N B : Set (Space d), IsOpen N ∧ x ∈ N ∧ IsOpen B ∧ y ∈ B ∧
      ∀ z ∈ N, ∀ w ∈ B, w - z ∈ strictCone k s := by
  let D : Set (Space d × Space d) := {p | p.2 - p.1 ∈ strictCone k s}
  have hD : IsOpen D := (strictCone_isOpen k s).preimage (continuous_snd.sub continuous_fst)
  have hp : (x, y) ∈ D := hy
  have hn : D ∈ 𝓝 (x, y) := hD.mem_nhds hp
  obtain ⟨N, B, hNo, hxN, hBo, hyB, hsub⟩ := mem_nhds_prod_iff'.mp hn
  exact ⟨N, B, hNo, hxN, hBo, hyB, fun z hz w hw => hsub (show (z, w) ∈ N ×ˢ B from ⟨hz, hw⟩)⟩

/-- A nonactive cone has an open region of strict high witnesses, uniformly
valid for nearby queries and contained in any given contact neighborhood. -/
theorem exists_high_witness_neighborhood {d : ℕ} (k : Fin d) (s : Bool)
    {ψ : Space d → ℝ} {x : Space d} {W : Set (Space d)}
    (hW : IsOpen W) (hxW : x ∈ W) (hcont : ContinuousOn ψ W)
    (hψ : DifferentiableAt ℝ ψ x)
    (hnot : ¬ ∀ q ∈ linfCone k s, ⟪gradient ψ x, q⟫_ℝ ≤ 0) :
    ∃ (ρ : ℝ) (N B : Set (Space d)), 0 < ρ ∧ IsOpen N ∧ x ∈ N ∧
      IsOpen B ∧ B.Nonempty ∧ B ⊆ W ∧
      (∀ w ∈ B, ψ x + 2 * ρ ≤ ψ w) ∧
      ∀ z ∈ N, ∀ w ∈ B, w - z ∈ strictCone k s := by
  obtain ⟨r, hr, hrW⟩ := Metric.mem_nhds_iff.mp (hW.mem_nhds hxW)
  obtain ⟨y, hyr, hycone, hyhigh⟩ := exists_strict_increase_of_not_active k s hψ hr hnot
  have hyW : y ∈ W := hrW hyr
  obtain ⟨N, B, hNo, hxN, hBo, hyB, hcone⟩ :=
    exists_robust_strictCone_neighborhoods k s hycone
  let ρ := (ψ y - ψ x) / 4
  have hρ : 0 < ρ := by dsimp [ρ]; linarith
  have hlt : ψ x + 2 * ρ < ψ y := by dsimp [ρ]; linarith
  have hcy : ContinuousAt ψ y := (hcont y hyW).continuousAt (hW.mem_nhds hyW)
  have he : ∀ᶠ w in 𝓝 y, ψ x + 2 * ρ < ψ w := hcy.eventually_const_lt hlt
  obtain ⟨V, hVsub, hVo, hVy⟩ := mem_nhds_iff.mp he
  refine ⟨ρ, N, B ∩ W ∩ V, hρ, hNo, hxN, (hBo.inter hW).inter hVo,
    ⟨y, ⟨⟨hyB, hyW⟩, hVy⟩⟩, ?_, ?_, ?_⟩
  · intro w hw
    exact hw.1.2
  · intro w hw
    exact (hVsub hw.2).le
  · intro z hz w hw
    exact hcone z hz w hw.1.1

/-- When a signed cone is uniquely active, the other cones admit high
witness regions with one common height margin and query neighborhood. -/
theorem exists_uniform_high_witness_neighborhoods {d : ℕ} (active : Fin d × Bool)
    {ψ : Space d → ℝ} {x : Space d} {W : Set (Space d)}
    (hW : IsOpen W) (hxW : x ∈ W) (hcont : ContinuousOn ψ W)
    (hψ : DifferentiableAt ℝ ψ x)
    (hunique : ∀ ks : Fin d × Bool, ks ≠ active →
      ¬ ∀ q ∈ linfCone ks.1 ks.2, ⟪gradient ψ x, q⟫_ℝ ≤ 0) :
    ∃ (ρ : ℝ) (N : Set (Space d)) (B : (Fin d × Bool) → Set (Space d)),
      0 < ρ ∧ IsOpen N ∧ x ∈ N ∧
      ∀ ks, ks ≠ active → IsOpen (B ks) ∧ (B ks).Nonempty ∧ B ks ⊆ W ∧
        (∀ w ∈ B ks, ψ x + 2 * ρ ≤ ψ w) ∧
        ∀ z ∈ N, ∀ w ∈ B ks, w - z ∈ strictCone ks.1 ks.2 := by
  classical
  let I := {ks : Fin d × Bool // ks ≠ active}
  have hex : ∀ t : I, ∃ (ρ : ℝ) (N B : Set (Space d)), 0 < ρ ∧ IsOpen N ∧ x ∈ N ∧
      IsOpen B ∧ B.Nonempty ∧ B ⊆ W ∧
      (∀ w ∈ B, ψ x + 2 * ρ ≤ ψ w) ∧
      ∀ z ∈ N, ∀ w ∈ B, w - z ∈ strictCone t.1.1 t.1.2 :=
    fun t => exists_high_witness_neighborhood t.1.1 t.1.2 hW hxW hcont hψ (hunique t.1 t.2)
  choose ρ N B hρ hNo hxN hBo hBn hBW hhigh hcone using hex
  have hi : Nonempty I := by
    refine ⟨⟨(active.1, !active.2), ?_⟩⟩
    intro he
    have hb := congrArg Prod.snd he
    cases active.2 <;> simp at hb
  obtain ⟨t, _, hmin⟩ := Set.exists_min_image (Set.univ : Set I) ρ Set.finite_univ Set.univ_nonempty
  let N' : Set (Space d) := ⋂ t : I, N t
  let B' : (Fin d × Bool) → Set (Space d) := fun ks => if h : ks ≠ active then B ⟨ks, h⟩ else ∅
  refine ⟨ρ t, N', B', hρ t, isOpen_iInter_of_finite hNo, ?_, ?_⟩
  · simp only [N', mem_iInter]
    exact hxN
  · intro ks hks
    let j : I := ⟨ks, hks⟩
    have hj : B' ks = B j := by simp [B', hks, j]
    rw [hj]
    refine ⟨hBo j, hBn j, hBW j, ?_, ?_⟩
    · intro w hw
      have hm : ρ t ≤ ρ j := hmin j (by simp)
      have hh := hhigh j w hw
      linarith
    · intro z hz w hw
      have hz' : z ∈ N j := (mem_iInter.mp hz) j
      exact hcone j z hz' w hw

/-- Lower-test recovery and eventual open-set occupancy provide simultaneous
high sampled witnesses in every nonactive cone. -/
theorem eventually_high_sampled_cone_witnesses {d : ℕ} (active : Fin d × Bool)
    (X : ℕ → Set (Space d)) {U W K : Set (Space d)}
    (hW : IsOpen W) (hWU : W ⊆ U) (hWK : W ⊆ K) (hK : IsCompact K)
    {ψ v : Space d → ℝ} {x : Space d} (hxW : x ∈ W)
    (hψ : DifferentiableAt ℝ ψ x) (hcont : Continuous ψ)
    (hv : ∀ y ∈ K, (v y : EReal) = lowerHalfRelaxedLimit
      (fun n => rescaledHeight linfNorm n (X n)) y)
    (htest : ∀ y ∈ K, ψ y ≤ v y)
    (hunique : ∀ ks : Fin d × Bool, ks ≠ active →
      ¬ ∀ q ∈ linfCone ks.1 ks.2, ⟪gradient ψ x, q⟫_ℝ ≤ 0)
    (hocc : ∀ B : Set (Space d), IsOpen B → B.Nonempty → B ⊆ U →
      ∀ᶠ n in atTop, (X n ∩ B).Nonempty) :
    ∃ (ρ : ℝ) (N : Set (Space d)), 0 < ρ ∧ IsOpen N ∧ x ∈ N ∧
      ∀ᶠ n in atTop, ∀ ks : Fin d × Bool, ks ≠ active →
        ∃ w ∈ X n, ψ x + ρ < rescaledHeight linfNorm n (X n) w ∧
          ∀ z ∈ N, w - z ∈ strictCone ks.1 ks.2 := by
  obtain ⟨ρ, N, B, hρ, hNo, hxN, hB⟩ :=
    exists_uniform_high_witness_neighborhoods active hW hxW hcont.continuousOn hψ hunique
  refine ⟨ρ, N, hρ, hNo, hxN, ?_⟩
  apply Filter.eventually_all.mpr
  intro ks
  by_cases hks : ks = active
  · exact Filter.Eventually.of_forall fun _ hk => (hk hks).elim
  · obtain ⟨hBo, hBn, hBW, hhigh, hcone⟩ := hB ks hks
    have hh := eventually_high_sample_of_lower_test X (hBW.trans hWK) hK v ψ
      hv hcont htest hρ hhigh
      (hocc (B ks) hBo hBn (hBW.trans hWU))
    filter_upwards [hh] with n hn _
    obtain ⟨w, ⟨hwX, hwB⟩, hwhigh⟩ := hn
    exact ⟨w, hwX, hwhigh, fun z hz => hcone z hz w hwB⟩

end ParetoPeeling.HigherDim
