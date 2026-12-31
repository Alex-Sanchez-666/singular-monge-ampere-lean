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

noncomputable def smoothAverage (μ : Measure E) (k V : E → ℝ) (t : ℝ) (x : E) :=
  ∫ u, k u * V (x + t • u) ∂μ

omit [FiniteDimensional ℝ E] [BorelSpace E] in
theorem smoothAverage_convolution (μ : Measure E) (k V : E → ℝ) {t : ℝ} (ht : t ≠ 0) :
    smoothAverage μ k V t =
      (k ⋆[ContinuousLinearMap.mul ℝ ℝ, μ] (fun y : E => V ((-t) • y))) ∘
        (fun x : E => (-t⁻¹) • x) := by
  funext x
  have he (u : E) : (-t) • ((-t⁻¹) • x - u) = x + t • u := by
    rw [smul_sub,smul_smul,neg_mul_neg,mul_inv_cancel₀ ht,one_smul,neg_smul,sub_neg_eq_add]
  simp only [smoothAverage,Function.comp_apply,convolution_def,he]
  rfl

theorem kernelD_convolution (μ : Measure E) [μ.IsAddHaarMeasure] {k V : E → ℝ}
    (hk : HasCompactSupport k) (hd : ContDiff ℝ 1 k) (hv : Continuous V) (a x : E) :
    kernelD a (k ⋆[ContinuousLinearMap.mul ℝ ℝ, μ] V) x =
      (kernelD a k ⋆[ContinuousLinearMap.mul ℝ ℝ, μ] V) x := by
  let L := ContinuousLinearMap.mul ℝ ℝ
  have hi := (hk.fderiv ℝ).convolutionExists_left (L.precompL E)
    (hd.continuous_fderiv one_ne_zero) (hv.locallyIntegrable (μ := μ)) x
  unfold kernelD
  rw [(hk.hasFDerivAt_convolution_left L hd (hv.locallyIntegrable (μ := μ)) x).fderiv]
  simp only [convolution_def,ContinuousLinearMap.integral_apply hi]
  rfl

end P21481
