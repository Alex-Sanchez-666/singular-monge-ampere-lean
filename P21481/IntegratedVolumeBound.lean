import P21481.IntegratedVolumeLimit
import P21481.CompactTestLimit
import P21481.BodyGainLimit
import P21481.BodyGainRank
open TopologicalSpace MeasureTheory Metric Set Filter Topology
open scoped ENNReal
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] [BorelSpace E] in
theorem integrated_volume_bound (μ : Measure E) (u : E → ℝ) {v : ℝ} :
    (∫⁻ w in Ioo 0 v, μ (sectionAt univ u w)) ≤
      μ (sectionAt univ u v) * ENNReal.ofReal v := by
  have he : (∫⁻ _w in Ioo 0 v, μ (sectionAt univ u v)) =
      μ (sectionAt univ u v) * ENNReal.ofReal v := by
    rw [setLIntegral_const,Real.volume_Ioo,sub_zero]
  refine le_trans (lintegral_mono_ae ?_) he.le
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with w hw
  exact measure_mono (sectionAt_mono hw.2.le)

end P21481
