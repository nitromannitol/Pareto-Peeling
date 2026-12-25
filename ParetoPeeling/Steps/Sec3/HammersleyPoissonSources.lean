import ParetoPeeling.Steps.Sec3.HammersleyCouplingStripLaws

/-! # Poisson source particles from a planar cloud

The spatial projections of points in a negative-time strip form the initial
source particles for the stationary Hammersley coupling.
-/

open Set MeasureTheory ProbabilityTheory Filter
open scoped NNReal
namespace ParetoPeeling

/-- Project the points in the source strip to the positive spatial half-line. -/
def hammersleyPoissonSources (Z : Set Plane) (γ : ℝ) : Set ℝ :=
  (fun z : Plane => z 1) '' (Z ∩ {z | -γ < z 0 ∧ z 0 ≤ 0 ∧ 0 < z 1})

/-- A source process of lower intensity is contained in the higher one. -/
theorem hammersleyPoissonSources_mono (Z : Set Plane) {γ δ : ℝ} (hγδ : γ ≤ δ) :
    hammersleyPoissonSources Z γ ⊆ hammersleyPoissonSources Z δ := by
  rintro x ⟨z, ⟨hz, hzlo, hzhi, hzx⟩, rfl⟩
  exact ⟨z, ⟨hz, by linarith, hzhi, hzx⟩, rfl⟩

/-- Source particles on a left ray are exactly the spatial projection of
the corresponding finite source rectangle. -/
theorem hammersleyPoissonSources_inter_Iic (Z : Set Plane) (γ L : ℝ) :
    hammersleyPoissonSources Z γ ∩ Iic L =
      (fun z : Plane => z 1) '' (Z ∩ hammersleyBaseSourceStrip γ L) := by
  ext x
  simp only [hammersleyPoissonSources, hammersleyBaseSourceStrip, planarCoordinateSet,
    Set.mem_inter_iff, Set.mem_image, Set.mem_setOf_eq, Set.mem_Iic, Set.mem_Ioc]
  constructor
  · rintro ⟨⟨z, ⟨hz, hzlo, hzhi, hpos⟩, rfl⟩, hL⟩
    exact ⟨z, ⟨hz, ⟨hzlo, hzhi⟩, hpos, hL⟩, rfl⟩
  · rintro ⟨z, ⟨hz, ⟨hzlo, hzhi⟩, hpos, hL⟩, rfl⟩
    exact ⟨⟨z, ⟨hz, hzlo, hzhi, hpos⟩, rfl⟩, hL⟩

/-- With distinct spatial coordinates, projecting a source strip preserves
its point count. -/
theorem hammersleyPoissonSources_encard (Z : Set Plane) (γ L : ℝ)
    (hcoord : ∀ x ∈ Z, ∀ y ∈ Z, x 1 = y 1 → x = y) :
    (hammersleyPoissonSources Z γ ∩ Iic L).encard =
      (Z ∩ hammersleyBaseSourceStrip γ L).encard := by
  rw [hammersleyPoissonSources_inter_Iic]
  apply Set.InjOn.encard_image
  intro x hx y hy hxy
  exact hcoord x hx.1 y hy.1 hxy

/-- A unit planar Poisson cloud yields a left-locally-finite source process,
and the source projection preserves all finite-ray point counts. -/
theorem poisson_hammersleySources_regular {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (Z : Ω → Set Plane) (hZ : IsPoissonPointProcess P Z volume) (γ : ℝ) :
    ∀ᵐ ω ∂P, HammersleyLeftFinite (hammersleyPoissonSources (Z ω) γ) ∧
      ∀ L, (hammersleyPoissonSources (Z ω) γ ∩ Iic L).encard =
        (Z ω ∩ hammersleyBaseSourceStrip γ L).encard := by
  have hfinite : ∀ n : ℕ, ∀ᵐ ω ∂P, (Z ω ∩ rect (pt (-γ) 0) (pt 0 n)).Finite := by
    intro n
    exact hZ.ae_finite_inter (isClosed_rect _ _).measurableSet
      (isCompact_rect _ _).measure_lt_top
  have hties := prop31NoTiesStep_holds Ω P Z volume hZ (by
    intro K hK
    refine ⟨1, fun B hB hBK => ?_⟩
    simp)
  filter_upwards [ae_all_iff.2 hfinite, hties] with ω hω hcoord
  constructor
  · intro r
    obtain ⟨n, hn⟩ := exists_nat_ge r
    rw [hammersleyPoissonSources_inter_Iic]
    apply ((hω n).image (fun z : Plane => z 1)).subset
    intro x hx
    obtain ⟨z, ⟨hz, ⟨hzlo, hzhi⟩, hpos, hr⟩, rfl⟩ := hx
    refine ⟨z, ⟨hz, ?_⟩, rfl⟩
    simp only [rect, pt_zero, pt_one, Set.mem_setOf_eq]
    exact ⟨hzlo.le, hzhi, hpos.le, hr.trans hn⟩
  · intro L
    exact hammersleyPoissonSources_encard (Z ω) γ L (fun x hx y hy he => hcoord x hx y hy (Or.inr he))

/-- Every nonnegative source ray has the expected Poisson count law. -/
theorem IsPoissonPointProcess.hasLaw_hammersleyPoissonSources_count
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : Ω → Set Plane}
    (hZ : IsPoissonPointProcess P Z volume) (γ L : ℝ) (hγ : 0 ≤ γ) (hL : 0 ≤ L) :
    HasLaw (fun ω => (hammersleyPoissonSources (Z ω) γ ∩ Iic L).encard.toNat)
      (poissonMeasure ⟨γ * L, mul_nonneg hγ hL⟩) P := by
  apply (hZ.hasLaw_baseSourceStrip γ L hγ hL).congr
  filter_upwards [poisson_hammersleySources_regular P Z hZ γ] with ω hω
  rw [hω.2 L]

end ParetoPeeling
