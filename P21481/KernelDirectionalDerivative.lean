import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import P21481.HessianKernelLimit
open TopologicalSpace Metric Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

noncomputable def kernelD (v : E) (f : E → ℝ) (x : E) := fderiv ℝ f x v

theorem kernelD_smooth {f : E → ℝ} (hf : ContDiff ℝ 2 f) (v : E) :
    ContDiff ℝ 1 (kernelD v f) := by
  exact (hf.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const

theorem kernelD_continuous {f : E → ℝ} (hf : ContDiff ℝ 1 f) (v : E) :
    Continuous (kernelD v f) :=
  (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const

theorem kernelD_support (v : E) (f : E → ℝ) :
    tsupport (kernelD v f) ⊆ tsupport f :=
  tsupport_fderiv_apply_subset ℝ v

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem kernel_ibp (μ : Measure E) [μ.IsAddHaarMeasure] {f g : E → ℝ}
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) (hk : HasCompactSupport f) (v : E) :
    (∫ x, kernelD v f x * g x ∂μ) = - ∫ x, f x * kernelD v g x ∂μ := by
  have hd : HasCompactSupport (kernelD v f) := hk.fderiv_apply ℝ v
  have h1 := ((kernelD_continuous hf v).mul hg.continuous).integrable_of_hasCompactSupport
    (μ := μ) (hd.mul_right (f' := g))
  have h2 := (hf.continuous.mul (kernelD_continuous hg v)).integrable_of_hasCompactSupport
    (μ := μ) (hk.mul_right (f' := kernelD v g))
  have h3 := (hf.continuous.mul hg.continuous).integrable_of_hasCompactSupport
    (μ := μ) (hk.mul_right (f' := g))
  exact neg_eq_iff_eq_neg.mp (integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (v := v) h1 h2 h3 (fun x _ => hf.differentiable one_ne_zero x)
      (fun x _ => hg.differentiable one_ne_zero x)).symm

end P21481
