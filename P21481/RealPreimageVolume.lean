import P21481.ChartProjectedMember
import P21481.UniformThinTest
open TopologicalSpace MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem real_preimage_volume (μ : Measure E) [μ.IsAddHaarMeasure]
    (L : E ≃ₗ[ℝ] E) (K : Set E) :
    μ.real K = volumeFactor L * μ.real (L ⁻¹' K) := by
  have h := scaled_slope_measure μ L (L ⁻¹' K)
  rw [image_preimage_eq _ L.surjective] at h
  rw [Measure.real,h,ENNReal.toReal_mul,ENNReal.toReal_ofReal (volumeFactor_pos L).le]
  rfl

end P21481
