import P21481.SchauderFrozen
import P21481.HessianKernelDerivative
import P21481.LocalHessian
open MeasureTheory Metric Set Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [μ.IsAddHaarMeasure]

variable {x : E} {r : ℝ} {f g : E → ℝ}

theorem schLocal_product (hf : Continuous f) (hs : tsupport f ⊆ closedBall x r)
    (hg : ContinuousOn g (closedBall x r)) : Integrable (fun w => f w * g w) μ := by
  apply schSupported_integrable μ (hf.continuousOn.mul hg)
  intro w hw
  change f w * g w = 0
  rw [image_eq_zero_of_notMem_tsupport (fun h => hw (hs h)),zero_mul]

theorem schLocal_ibp (hf : ContDiff ℝ 1 f) (hs : tsupport f ⊆ closedBall x r)
    (hg : ∀ w ∈ closedBall x r, ContDiffAt ℝ 1 g w) (v : E) :
    (∫ w, f w * kernelD v g w ∂μ) = - ∫ w, kernelD v f w * g w ∂μ := by
  have hc : ContinuousOn g (closedBall x r) := fun w hw =>
    (hg w hw).continuousAt.continuousWithinAt
  have hd : ContinuousOn (kernelD v g) (closedBall x r) := by
    intro w hw
    exact (((hg w hw).fderiv_right (m:=0) (by norm_num)).continuousAt.clm_apply
      continuousAt_const).continuousWithinAt
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (v:=v)
    (schLocal_product μ (kernelD_continuous hf v) ((kernelD_support v f).trans hs) hc)
    (schLocal_product μ hf.continuous hs hd) (schLocal_product μ hf.continuous hs hc)
    (fun w _ => hf.differentiable one_ne_zero w)
    (fun w hw => (hg w (hs hw)).differentiableAt one_ne_zero)

theorem schLocal_twice (hf : ContDiff ℝ 2 f) (hs : tsupport f ⊆ closedBall x r)
    (hg : ∀ w ∈ closedBall x r, ContDiffAt ℝ 2 g w) (a b : E) :
    (∫ w, f w * kernelD b (kernelD a g) w ∂μ) =
      ∫ w, kernelD a (kernelD b f) w * g w ∂μ := by
  have hd : ∀ w ∈ closedBall x r, ContDiffAt ℝ 1 (kernelD a g) w :=
    fun w hw => ((hg w hw).fderiv_right (m:=1) (by norm_num)).clm_apply contDiffAt_const
  rw [schLocal_ibp μ (hf.of_le (by norm_num)) hs hd b,
    schLocal_ibp μ (kernelD_smooth hf b) ((kernelD_support b f).trans hs)
      (fun w hw => (hg w hw).of_le (by norm_num)) a,neg_neg]

end P21481
