import P21481.SmoothAverageDerivative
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

theorem smoothAverage_twice (μ : Measure E) [μ.IsAddHaarMeasure] {k V : E → ℝ}
    (hk : HasCompactSupport k) (hd : ContDiff ℝ 2 k) (hv : Continuous V)
    {t : ℝ} (ht : t ≠ 0) (a b x : E) :
    kernelD a (kernelD b (smoothAverage μ k V t)) x =
      smoothAverage μ (kernelD a (kernelD b k)) V t x / t^2 := by
  have hb : HasCompactSupport (kernelD b k) := hk.fderiv_apply ℝ b
  have he (f : E → ℝ) : kernelD a ((-t⁻¹) • f) x = (-t⁻¹) * kernelD a f x := by
    unfold kernelD
    rw [fderiv_const_smul_field]
    rfl
  rw [smoothAverage_derivative μ hk (hd.of_le (by norm_num)) hv ht b,he,
    smoothAverage_derivative μ hb (kernelD_smooth hd b) hv ht a,Pi.smul_apply,smul_eq_mul]
  ring

end P21481
