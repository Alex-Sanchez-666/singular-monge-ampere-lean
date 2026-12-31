import P21481.KernelDirectionalDerivative
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import P21481.HessianKernelLimit
open TopologicalSpace Metric Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [FiniteDimensional ℝ E]

theorem hessian_kernelD {V : E → ℝ} (hv : ContDiff ℝ 2 V) (x a b : E) :
    ⟪a,fderiv ℝ (gradient V) x b⟫ = kernelD b (kernelD a V) x := by
  have hg : ContDiff ℝ 1 (gradient V) :=
    (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.comp
      (hv.fderiv_right (by norm_num))
  have he : kernelD a V = (innerSL ℝ a) ∘ gradient V := by
    funext y
    change fderiv ℝ V y a = ⟪a,gradient V y⟫
    rw [real_inner_comm,inner_gradient_left]
  rw [he]
  unfold kernelD
  rw [fderiv_comp x (innerSL ℝ a).differentiableAt (hg.differentiable one_ne_zero x),
    ContinuousLinearMap.fderiv]
  rfl

end P21481
