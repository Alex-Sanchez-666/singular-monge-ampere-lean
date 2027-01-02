import P21481.SchauderLocalIBP
import P21481.HessianKernelDerivative
import P21481.LocalHessian
open MeasureTheory Metric Set Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [μ.IsAddHaarMeasure]

variable {x : E} {r : ℝ} {f g : E → ℝ}

omit [MeasurableSpace E] [BorelSpace E] in
theorem schHessian_entry (hg : ContDiffAt ℝ 2 g x) (a b : E) :
    ⟪a,fderiv ℝ (gradient g) x b⟫ = kernelD b (kernelD a g) x := by
  have he : kernelD a g = (innerSL ℝ a) ∘ gradient g := by
    funext y
    change fderiv ℝ g y a = ⟪a,gradient g y⟫
    rw [real_inner_comm,inner_gradient_left]
  rw [he]
  unfold kernelD
  rw [fderiv_comp x (innerSL ℝ a).differentiableAt
    ((gradient_c_one hg).differentiableAt one_ne_zero),ContinuousLinearMap.fderiv]
  rfl

omit [MeasurableSpace E] [BorelSpace E] in
theorem schHessian_zero (hf : ContDiff ℝ 2 f) {w : E} (hw : w ∉ tsupport f) :
    fderiv ℝ (gradient f) w = 0 := by
  ext b
  apply ext_inner_left ℝ
  intro a
  rw [hessian_kernelD hf]
  have hn : w ∉ tsupport (kernelD a f) := fun h => hw (kernelD_support a f h)
  unfold kernelD at *
  rw [fderiv_of_notMem_tsupport ℝ hn]
  simp

omit [BorelSpace E] [μ.IsAddHaarMeasure] in
theorem schIntegral_entry {H : E → E →L[ℝ] E} (hi : Integrable H μ) (a b : E) :
    ⟪a,(∫ w, H w ∂μ) b⟫ = ∫ w, ⟪a,H w b⟫ ∂μ :=
  (((innerSL ℝ a).comp (ContinuousLinearMap.apply ℝ E b)).integral_comp_comm hi).symm

theorem schHessian_transfer (hf : ContDiff ℝ 2 f) (hs : tsupport f ⊆ closedBall x r)
    (hg : ∀ w ∈ closedBall x r, ContDiffAt ℝ 2 g w) :
    (∫ w, f w • fderiv ℝ (gradient g) w ∂μ) =
      ∫ w, g w • fderiv ℝ (gradient f) w ∂μ := by
  have hi : Integrable (fun w => f w • fderiv ℝ (gradient g) w) μ := by
    apply schSupported_integrable μ (x:=x) (r:=r)
    · intro w hw
      exact (hf.continuous.continuousAt.smul
        ((gradient_c_one (hg w hw)).fderiv_right (m:=0) (by norm_num)).continuousAt).continuousWithinAt
    · intro w hw
      rw [image_eq_zero_of_notMem_tsupport (fun h => hw (hs h)),zero_smul]
  have hj : Integrable (fun w => g w • fderiv ℝ (gradient f) w) μ := by
    apply schSupported_integrable μ (x:=x) (r:=r)
    · intro w hw
      exact ((hg w hw).continuousAt.smul
        ((gradient_c_one (hf.contDiffAt (x:=w))).fderiv_right (m:=0) (by norm_num)).continuousAt).continuousWithinAt
    · intro w hw
      rw [schHessian_zero hf (fun h => hw (hs h)),smul_zero]
  ext b
  apply ext_inner_left ℝ
  intro a
  rw [schIntegral_entry μ hi,schIntegral_entry μ hj]
  simp only [smul_apply,real_inner_smul_right]
  refine Eq.trans ?_ ((schLocal_twice μ hf hs hg a b).trans ?_)
  · apply integral_congr_ae
    filter_upwards with w
    by_cases hw : w ∈ closedBall x r
    · rw [schHessian_entry (hg w hw)]
    · rw [image_eq_zero_of_notMem_tsupport (fun h => hw (hs h)),zero_mul,zero_mul]
  · apply integral_congr_ae
    filter_upwards with w
    have h : ⟪fderiv ℝ (gradient f) w a,b⟫ = ⟪a,fderiv ℝ (gradient f) w b⟫ :=
      local_hessian_symm hf.contDiffAt a b
    rw [← hessian_kernelD hf,real_inner_comm (fderiv ℝ (gradient f) w a) b,h,mul_comm]

end P21481
