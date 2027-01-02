import P21481.SchauderMixed
import P21481.SmoothPlus
open scoped ContDiff
open MeasureTheory Metric Set Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [μ.IsAddHaarMeasure] {x : E} {r : ℝ} {f g : E → ℝ}

theorem schCross_integrable (hf : ContDiff ℝ 2 f) (hs : tsupport f ⊆ closedBall x r)
    (hg : ∀ w ∈ closedBall x r, ContDiffAt ℝ 2 g w)
    (L : (E →L[ℝ] E) →L[ℝ] ℝ) :
    Integrable (fun w => L (fderiv ℝ (gradient f) w) • fderiv ℝ (gradient g) w) μ ∧
    Integrable (fun w => L (fderiv ℝ (gradient g) w) • fderiv ℝ (gradient f) w) μ := by
  have hc (w : E) : ContinuousAt (fderiv ℝ (gradient f)) w :=
    ((gradient_c_one (hf.contDiffAt (x:=w))).fderiv_right (m:=0) (by norm_num)).continuousAt
  have hd (w : E) (hw : w ∈ closedBall x r) : ContinuousAt (fderiv ℝ (gradient g)) w :=
    ((gradient_c_one (hg w hw)).fderiv_right (m:=0) (by norm_num)).continuousAt
  constructor
  · apply schSupported_integrable μ (x:=x) (r:=r)
    · exact fun w hw => ((L.continuous.continuousAt.comp (hc w)).smul
        (hd w hw)).continuousWithinAt
    · intro w hw
      rw [schHessian_zero hf (fun h => hw (hs h)),map_zero,zero_smul]
  · apply schSupported_integrable μ (x:=x) (r:=r)
    · exact fun w hw => ((L.continuous.continuousAt.comp (hd w hw)).smul
        (hc w)).continuousWithinAt
    · intro w hw
      rw [schHessian_zero hf (fun h => hw (hs h)),smul_zero]

theorem schCross_entry (hf : ContDiff ℝ 3 f) (hs : tsupport f ⊆ closedBall x r)
    (hg : ∀ w ∈ closedBall x r, ContDiffAt ℝ 2 g w) (a b : E) :
    (∫ w, ⟪a,fderiv ℝ (gradient f) w b⟫ • fderiv ℝ (gradient g) w ∂μ) =
    ∫ w, ⟪a,fderiv ℝ (gradient g) w b⟫ • fderiv ℝ (gradient f) w ∂μ := by
  have h₂ : ContDiff ℝ 2 f := hf.of_le (by norm_num)
  obtain ⟨hi,hj⟩ := schCross_integrable μ h₂ hs hg
    ((innerSL ℝ a).comp (ContinuousLinearMap.apply ℝ E b))
  change Integrable (fun w => ⟪a,fderiv ℝ (gradient f) w b⟫ • fderiv ℝ (gradient g) w) μ at hi
  change Integrable (fun w => ⟪a,fderiv ℝ (gradient g) w b⟫ • fderiv ℝ (gradient f) w) μ at hj
  ext j
  apply ext_inner_left ℝ
  intro i
  refine (schIntegral_entry μ hi i j).trans (Eq.trans ?_ (schIntegral_entry μ hj i j).symm)
  simp only [smul_apply,real_inner_smul_right]
  refine Eq.trans ?_ ((schMixed_twice μ hf hs hg i j a b).trans ?_)
  · apply integral_congr_ae
    filter_upwards with w
    by_cases hw : w ∈ closedBall x r
    · rw [hessian_kernelD h₂,schHessian_entry (hg w hw)]
    · rw [hessian_kernelD h₂]
      have hz : w ∉ tsupport (kernelD b (kernelD a f)) :=
        fun h => hw (hs (kernelD_support a f (kernelD_support b _ h)))
      rw [image_eq_zero_of_notMem_tsupport hz,zero_mul,zero_mul]
  · apply integral_congr_ae
    filter_upwards with w
    rw [mul_comm,hessian_kernelD h₂]
    by_cases hw : w ∈ closedBall x r
    · rw [schHessian_entry (hg w hw)]
    · have hz : w ∉ tsupport (kernelD j (kernelD i f)) :=
        fun h => hw (hs (kernelD_support i f (kernelD_support j _ h)))
      rw [image_eq_zero_of_notMem_tsupport hz,mul_zero,mul_zero]

end P21481
