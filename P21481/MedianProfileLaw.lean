import P21481.MedianCondScale
import P21481.MedianUnitLaw
import P21481.MedianCondBall
import P21481.MedianZoomTest
open MeasureTheory Set Metric Filter Topology ProbabilityTheory
open scoped ENNReal Pointwise
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [μ.IsAddHaarMeasure]

theorem median_profile_law {d : ℕ} (hd : Module.finrank ℝ E = d)
    {R : ℝ} (hr : 0 < R) :
    (rankLaw μ).map (medianProfile d R) = ProbabilityTheory.cond μ (closedBall 0 R) := by
  cases d with
  | zero => have : 0 < Module.finrank ℝ E := Module.finrank_pos; omega
  | succ n =>
    have he : medianProfile (E:=E) (n+1) R =
        (fun x : E => R • x) ∘ medianProfile (n+1) 1 := by
      funext x
      simp [medianProfile,smul_smul]
    rw [he,← Measure.map_map (measurable_const_smul R) (medianProfile_measurable _ _),
      median_unit_law μ hd,median_cond_ball μ (μ.addHaar_sphere _ _)]
    exact median_cond_scale μ hr (measure_ball_pos μ _ one_pos).ne' measure_ball_ne_top
      (ENNReal.ofReal_pos.mpr (pow_pos hr _)).ne' ENNReal.ofReal_ne_top
      (fun S _ => μ.addHaar_smul_of_nonneg hr.le S)
end P21481
