import P21481.GradientSlope
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import P21481.HessianKernelLimit
open TopologicalSpace Metric Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [FiniteDimensional ℝ E]

theorem convex_hessian_nonneg {V : E → ℝ} (hc : ConvexOn ℝ univ V)
    (hv : ContDiff ℝ 2 V) (x v : E) : 0 ≤ ⟪fderiv ℝ (gradient V) x v,v⟫ := by
  have hg : ContDiff ℝ 1 (gradient V) :=
    (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.comp
      (hv.fderiv_right (by norm_num))
  have hs (y : E) := gradient_slope isOpen_univ hc (mem_univ y) (hv.differentiable (by norm_num) y)
  have ht := (((hg.differentiable one_ne_zero x).hasFDerivAt).hasLineDerivAt v).tendsto_slope_zero_right
  apply ge_of_tendsto (ht.inner (𝕜 := ℝ) (tendsto_const_nhds (x := v)))
  filter_upwards [self_mem_nhdsWithin] with t h
  change 0 < t at h
  have h1 := hs x (x + t • v) (mem_univ _)
  have h2 := hs (x + t • v) x (mem_univ _)
  rw [add_sub_cancel_left,real_inner_smul_right] at h1
  rw [← neg_sub,add_sub_cancel_left,inner_neg_right,real_inner_smul_right] at h2
  simp only [real_inner_smul_left,inner_sub_left]
  apply mul_nonneg (inv_nonneg.mpr h.le)
  apply nonneg_of_mul_nonneg_right _ h
  linarith only [h1,h2]

end P21481
