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

theorem smoothAverage_derivative (μ : Measure E) [μ.IsAddHaarMeasure] {k V : E → ℝ}
    (hk : HasCompactSupport k) (hd : ContDiff ℝ 1 k) (hv : Continuous V)
    {t : ℝ} (ht : t ≠ 0) (a : E) :
    kernelD a (smoothAverage μ k V t) =
      (-t⁻¹) • smoothAverage μ (kernelD a k) V t := by
  let F := fun y : E => V ((-t) • y)
  have hf : Continuous F := by unfold F; fun_prop
  let L := ContinuousLinearMap.mul ℝ ℝ
  let R : E →L[ℝ] E := (-t⁻¹) • ContinuousLinearMap.id ℝ E
  funext x
  rw [smoothAverage_convolution μ k V ht,smoothAverage_convolution μ _ V ht]
  change fderiv ℝ ((k ⋆[L, μ] F) ∘ R) x a =
    (-t⁻¹) • (kernelD a k ⋆[L, μ] F) (R x)
  have h := hk.hasFDerivAt_convolution_left L hd (hf.locallyIntegrable (μ := μ)) (R x)
  rw [fderiv_comp x h.differentiableAt R.differentiableAt,R.fderiv,
    ContinuousLinearMap.comp_apply]
  change fderiv ℝ (k ⋆[L, μ] F) (R x) ((-t⁻¹) • a) = _
  rw [map_smul]
  exact congrArg (fun z : ℝ => (-t⁻¹) • z) (kernelD_convolution μ hk hd hf a (R x))

end P21481
