import P21481.PairedVolume
import P21481.HeightMassRatio
import P21481.HeightVolumePower
import P21481.EllipsoidMomentUpper
open MeasureTheory Metric Set Filter Topology
open scoped RealInnerProductSpace ENNReal
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Nontrivial E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [μ.IsAddHaarMeasure]

theorem view_mass_volume (T L B : E ≃ₗ[ℝ] E) {s t M ε : ℝ}
    (ht : 0 < t) (hs : 0 < s) (hM : 0 < M) (hε : ε ≤ 1/2)
    (hpair : ∀ x y : E, ⟪L y,T x⟫ = t * ⟪y,x⟫) (hBT : ∀ x : E, B (T x) = s • x)
    {u : E → ℝ} {a : E} (hc : ConvexOn ℝ univ u) (hn : ∀ z, 0 ≤ u z) (hu0 : u 0 = 0)
    (hi : closedBall a 1 ⊆ L ⁻¹' sectionAt univ u t)
    (ho : L ⁻¹' sectionAt univ u t ⊆ closedBall (0:E) M)
    (hma : ∀ A : Set E, MeasurableSet A →
      ENNReal.ofReal (1-ε) * singularRadialMeasure μ A ≤ μ (slopeImage univ u A) ∧
      μ (slopeImage univ u A) ≤ ENNReal.ofReal (1+ε) * singularRadialMeasure μ A) :
    let d := Module.finrank ℝ E
    let c := μ.real (ball (0:E) (1/2)) / (9/2)
    let V := volumeFactor L
    let P := ENNReal.ofReal s * angularMoment μ (B:E →ₗ[ℝ] E)
    0 < c ∧ P ≠ ⊤ ∧ c ≤ P.toReal / V ∧
      P.toReal / V ≤ 2*(M+1)*μ.real (closedBall (0:E) M) ∧
      V ≤ (c⁻¹ ^ d) ^ (1 / ((d+1:ℕ):ℝ)) * t ^ ((d:ℝ) / ((d+1:ℕ):ℝ)) := by
  intro d c V P
  have h := entire_mass_bounds μ T L B (c:=1/2) (C:=3/2) ht hs hM hpair hBT hc hn hu0 hi ho
    (fun r _ _ => by
      have hA : MeasurableSet (T '' ball (0:E) r) :=
        T.toContinuousLinearEquiv.toHomeomorph.measurableEmbedding.measurableSet_image.mpr
          measurableSet_ball
      obtain ⟨hl,hh⟩ := hma _ hA
      exact ⟨le_trans (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (by linarith)) bot_le) hl,
        hh.trans (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (by linarith)) bot_le)⟩)
  have hV := volumeFactor_pos L
  obtain ⟨hf,hl,hh⟩ := height_mass_ratio μ hM hV h.1 h.2
  have hc' : 0 < c := div_pos (ENNReal.toReal_pos
    (measure_ball_pos μ _ (by norm_num : (0:ℝ) < 1/2)).ne' measure_ball_ne_top) (by norm_num)
  exact ⟨hc',hf,hl,hh,height_volume_power ht hc' hV hl
    (ellipsoid_moment_upper μ T B hs hBT) (paired_volume T L ht hpair)⟩
end P21481
