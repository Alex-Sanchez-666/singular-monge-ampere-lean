import P21481.NormalMass
import P21481.RankWidth
import P21481.Restriction
open MeasureTheory Metric Set
open scoped RealInnerProductSpace ENNReal
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Nontrivial E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [μ.IsAddHaarMeasure]
  {D : Set E} {u : E → ℝ}

/-- Uniform comparison for all sufficiently small heights and every
choice of paired coordinates satisfying the indicated section bounds. -/
theorem uniform_normal_mass_width (ho : IsOpen D) (hc : ConvexOn ℝ D u)
    (hu : u 0 = 0) (hn : ∀ z ∈ D, 0 ≤ u z) (hma : ComparableMA μ D u)
    {M : ℝ} (hM : 0 < M) :
    ∃ R c C δ : ℝ, 0 < R ∧ closedBall (0:E) R ⊆ D ∧ 0 < c ∧ 0 < C ∧ 0 < δ ∧
    (∀ W > (0:ℝ), ∃ η > 0, ∀ t ∈ Ioc 0 η, ∀ e : E, ‖e‖ = 1 → ∀ b l : ℝ,
      (∀ y ∈ sectionAt (closedBall (0:E) R) u t, |⟪y,e⟫ - b| ≤ l) → W*t ≤ l) ∧
    ∀ t ∈ Ioc 0 δ, ∀ s > (0:ℝ), ∀ (T L B : E ≃ₗ[ℝ] E) (a : E),
    (∀ x y : E, ⟪L y,T x⟫ = t * ⟪y,x⟫) → (∀ x : E, B (T x) = s • x) →
    closedBall a 1 ⊆ L ⁻¹' sectionAt (closedBall (0:E) R) u t →
    L ⁻¹' sectionAt (closedBall (0:E) R) u t ⊆ closedBall (0:E) M →
    let P := ENNReal.ofReal s * angularMoment μ (B:E →ₗ[ℝ] E)
    ENNReal.ofReal c * (ENNReal.ofReal (1/(M+1)) * P) ≤
      ENNReal.ofReal (volumeFactor L) * μ (closedBall (0:E) M) ∧
    ENNReal.ofReal (volumeFactor L) * μ (ball (0:E) (1/2)) ≤
      ENNReal.ofReal C * (ENNReal.ofReal 3 * P) := by
  obtain ⟨R,hr,hD,H⟩ := radial_section_width ho hc hu hn hma
  obtain ⟨c,C,b,hc0,hcC,hb,_,hm⟩ := hma
  have hp := lt_min hr hb
  obtain ⟨_,δ,hδ,Hδ⟩ := H (3*M/min R b) (by positivity)
  refine ⟨R,c,C,δ,hr,hD,hc0,hc0.trans_le hcC,hδ,?_,?_⟩
  · intro W hW
    obtain ⟨_,η,hη,hw⟩ := H W hW
    exact ⟨η,hη,fun t ht => (hw t ht).2⟩
  intro t ht s hs T L B a hpair hBT hi he
  have hT := rank_ball_from_width T L ht.1 hM hp hpair he (Hδ t ht).2
  have hR := hT.trans (ball_subset_ball (min_le_left R b))
  let f := T.toContinuousLinearEquiv.toHomeomorph
  refine normal_mass_bounds μ T L B ht.1 hs hM hpair hBT
    (D:=closedBall (0:E) R) (u:=u) ?_ ?_ (fun z hz => hn z (hD hz)) hu
    (hR.trans ball_subset_closedBall) hi he ?_
  · exact f.isCompact_preimage.mpr (isCompact_closedBall _ _)
  · exact (((hc.continuousOn ho).mono hD).comp f.continuous.continuousOn
      (fun _ h => h)).div_const t
  intro r _ hr3
  have hsub := image_mono (f:=⇑T) (ball_subset_ball (x:=(0:E)) hr3)
  rw [slopeImage_closedBall_restrict hc hD (hsub.trans hR)]
  exact hm _ (hsub.trans (hT.trans (ball_subset_ball (min_le_right R b))))
    (f.measurableEmbedding.measurableSet_image.mpr measurableSet_ball)

theorem uniform_normal_mass (ho : IsOpen D) (hc : ConvexOn ℝ D u)
    (hu : u 0 = 0) (hn : ∀ z ∈ D, 0 ≤ u z) (hma : ComparableMA μ D u)
    {M : ℝ} (hM : 0 < M) :
    ∃ R c C δ : ℝ, 0 < R ∧ closedBall (0:E) R ⊆ D ∧ 0 < c ∧ 0 < C ∧ 0 < δ ∧
    ∀ t ∈ Ioc 0 δ, ∀ s > (0:ℝ), ∀ (T L B : E ≃ₗ[ℝ] E) (a : E),
    (∀ x y : E, ⟪L y,T x⟫ = t * ⟪y,x⟫) → (∀ x : E, B (T x) = s • x) →
    closedBall a 1 ⊆ L ⁻¹' sectionAt (closedBall (0:E) R) u t →
    L ⁻¹' sectionAt (closedBall (0:E) R) u t ⊆ closedBall (0:E) M →
    let P := ENNReal.ofReal s * angularMoment μ (B:E →ₗ[ℝ] E)
    ENNReal.ofReal c * (ENNReal.ofReal (1/(M+1)) * P) ≤
      ENNReal.ofReal (volumeFactor L) * μ (closedBall (0:E) M) ∧
    ENNReal.ofReal (volumeFactor L) * μ (ball (0:E) (1/2)) ≤
      ENNReal.ofReal C * (ENNReal.ofReal 3 * P) := by
  obtain ⟨R,c,C,δ,hr,hD,hc0,hC,hδ,_,H⟩ := uniform_normal_mass_width ho hc hu hn hma hM
  exact ⟨R,c,C,δ,hr,hD,hc0,hC,hδ,H⟩
end P21481
