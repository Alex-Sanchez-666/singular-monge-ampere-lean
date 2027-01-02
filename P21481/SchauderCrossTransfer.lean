import P21481.SchauderCross
import P21481.SmoothPlus
open scoped ContDiff
open MeasureTheory Metric Set Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [μ.IsAddHaarMeasure] {x : E} {r : ℝ} {f g : E → ℝ}

/-- Exchange the two Hessians under an arbitrary frozen linear functional.
Only the test function is differentiated three times. -/
theorem schCross_transfer (hf : ContDiff ℝ 3 f) (hs : tsupport f ⊆ closedBall x r)
    (hg : ∀ w ∈ closedBall x r, ContDiffAt ℝ 2 g w)
    (L : (E →L[ℝ] E) →L[ℝ] ℝ) :
    (∫ w, L (fderiv ℝ (gradient f) w) • fderiv ℝ (gradient g) w ∂μ) =
     ∫ w, L (fderiv ℝ (gradient g) w) • fderiv ℝ (gradient f) w ∂μ := by
  have h₂ : ContDiff ℝ 2 f := hf.of_le (by norm_num)
  obtain ⟨hi,hj⟩ := schCross_integrable μ h₂ hs hg L
  ext b
  apply ext_inner_left ℝ
  intro a
  obtain ⟨hu,hv⟩ := schCross_integrable μ h₂ hs hg
    ((innerSL ℝ a).comp (ContinuousLinearMap.apply ℝ E b))
  change Integrable (fun w => ⟪a,fderiv ℝ (gradient f) w b⟫ • fderiv ℝ (gradient g) w) μ at hu
  change Integrable (fun w => ⟪a,fderiv ℝ (gradient g) w b⟫ • fderiv ℝ (gradient f) w) μ at hv
  have h := congrArg L (schCross_entry μ hf hs hg a b)
  rw [← L.integral_comp_comm hu,← L.integral_comp_comm hv] at h
  rw [schIntegral_entry μ hi,schIntegral_entry μ hj]
  simp only [smul_apply,real_inner_smul_right]
  simp only [map_smul,smul_eq_mul] at h
  simpa only [mul_comm] using h.symm

end P21481
