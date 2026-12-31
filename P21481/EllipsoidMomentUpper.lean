import P21481.RadialRearrangement
import P21481.EllipsoidComparison
open MeasureTheory Metric Set Filter Topology
open scoped RealInnerProductSpace ENNReal
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Nontrivial E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [μ.IsAddHaarMeasure]

theorem ellipsoid_moment_upper (T B : E ≃ₗ[ℝ] E) {s : ℝ} (hs : 0 < s)
    (hBT : ∀ x : E, B (T x) = s • x) :
    let P := ENNReal.ofReal s * angularMoment μ (B:E →ₗ[ℝ] E)
    P.toReal ^ Module.finrank ℝ E ≤ volumeFactor T := by
  intro P
  let d := Module.finrank ℝ E
  have hd : 0 < d := Module.finrank_pos
  have hv := volumeFactor_pos T
  let r := volumeFactor T ^ (1/(d:ℝ))
  have hr : 0 < r := by unfold r; positivity
  have he : r^d = volumeFactor T := by
    unfold r
    rw [← Real.rpow_mul_natCast hv.le,one_div_mul_cancel (by positivity),Real.rpow_one]
  have hvol : μ (T '' ball (0:E) 1) = μ (ball (0:E) r) := by
    rw [scaled_slope_measure,μ.addHaar_ball_of_pos 0 hr,he]
  have hA : MeasurableSet (T '' ball (0:E) 1) := T.toContinuousLinearEquiv.toHomeomorph.measurableEmbedding.measurableSet_image.mpr
    measurableSet_ball
  have h := radial_rearrangement μ hA hr hvol
  rw [ellipsoid_ball_mass μ T B hs hBT one_pos,ENNReal.ofReal_one,one_mul] at h
  have hb := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
  rw [ENNReal.toReal_ofReal hr.le] at hb
  exact (pow_le_pow_left₀ ENNReal.toReal_nonneg hb d).trans_eq he
end P21481
