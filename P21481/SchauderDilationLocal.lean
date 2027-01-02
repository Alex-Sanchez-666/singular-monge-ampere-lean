import P21481.SchauderMass
import P21481.SchauderDilation
open MeasureTheory Metric Set Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [μ.IsAddHaarMeasure] {a K c r : ℝ} {B : E →L[ℝ] E}

theorem schSupported_integrable {F : Type*} [NormedAddCommGroup F] {f : E → F}
    {x : E} (hf : ContinuousOn f (closedBall x r))
    (hz : ∀ w ∉ closedBall x r, f w = 0) : Integrable f μ := by
  have h := (integrable_indicator_iff measurableSet_closedBall).mpr
    (hf.integrableOn_compact (isCompact_closedBall x r) (μ:=μ))
  have he : (closedBall x r).indicator f = f := by
    funext w
    by_cases hw : w ∈ closedBall x r
    · exact indicator_of_mem hw _
    · rw [indicator_of_notMem hw,hz w hw]
  rwa [he] at h

/-- Local properties used in averaging the Hessian. No regularity of H
is required outside the closed ball. -/
theorem schDilation_local (ha : 0 < a) (hk : 0 < K)
    (hl : ∀ v, ‖v‖ ^ 2 ≤ schQuad (K^2/a) B v)
    (hu : ∀ v, ⟪B v,v⟫ ≤ ‖v‖ ^ 2 / a) (hr : 0 < r)
    {x : E} {H : E → E →L[ℝ] E} (hc : ContinuousOn H (closedBall x r)) :
    let k := schDilation μ (schProfile (K^2/a) B) x r
    Integrable k μ ∧ (∫ w, k w ∂μ) = 1 ∧
    (∀ w, 0 ≤ k w) ∧ (∀ w ∉ closedBall x r, k w = 0) ∧
    Integrable (fun w => k w • H w) μ := by
  obtain ⟨hp,hm⟩ := schProfile_mass μ ha hk hl hu
  have hpos := hp.trans_le hm
  have hcont := (schDilation_smooth μ (K^2/a) B x r).continuous
  have hz : ∀ w ∉ closedBall x r, schDilation μ (schProfile (K^2/a) B) x r w = 0 :=
    fun _ hw => schDilation_zero μ hl hr hw
  refine ⟨schSupported_integrable μ hcont.continuousOn hz,
    schDilation_mass μ hpos x hr,fun w => ?_,hz,?_⟩
  · exact div_nonneg schCut.nonneg (mul_nonneg (pow_nonneg hr.le _) hpos.le)
  · apply schSupported_integrable μ (hcont.continuousOn.smul hc)
    intro w hw
    change schDilation μ (schProfile (K^2/a) B) x r w • H w = 0
    rw [hz w hw,zero_smul]

end P21481
