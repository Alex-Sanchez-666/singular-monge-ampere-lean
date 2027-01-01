import P21481.MedianZoom
import P21481.GradientRegions
import P21481.PlaneLocalTransfer
open MeasureTheory Set Metric Filter Topology ProbabilityTheory
open scoped ENNReal Pointwise
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [μ.IsAddHaarMeasure]

omit [Nontrivial E] in
theorem medianZoom_measurable (d : ℕ) (u : E → ℝ) (a : ℝ) :
    Measurable (medianZoom d u a) :=
  (((gradient_measurable u).comp (measurable_const_smul a)).sub measurable_const).const_smul _

omit [Nontrivial E] [FiniteDimensional ℝ E] in
theorem medianProfile_measurable (d : ℕ) (R : ℝ) :
    Measurable (medianProfile (E:=E) d R) :=
  (measurable_const.mul (measurable_norm.pow_const _)).smul measurable_id
end P21481
