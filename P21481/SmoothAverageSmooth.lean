import P21481.SmoothAverage
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import P21481.KernelDirectionalDerivative
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import P21481.HessianKernelLimit
open TopologicalSpace Metric Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
open scoped Convolution

theorem smoothAverage_smooth (μ : Measure E) [μ.IsAddHaarMeasure] {k V : E → ℝ}
    {n : ENat} (hk : HasCompactSupport k) (hd : ContDiff ℝ n k) (hv : Continuous V)
    {t : ℝ} (ht : t ≠ 0) : ContDiff ℝ n (smoothAverage μ k V t) := by
  rw [smoothAverage_convolution μ k V ht]
  have hf : Continuous (fun y : E => V ((-t) • y)) := by fun_prop
  exact (hk.contDiff_convolution_left (ContinuousLinearMap.mul ℝ ℝ) hd
    (hf.locallyIntegrable (μ := μ))).comp (contDiff_const.smul contDiff_id)

end P21481
