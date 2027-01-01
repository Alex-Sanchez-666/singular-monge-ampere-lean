import P21481.MedianRankCondition
import P21481.MedianZoom
open MeasureTheory Set Metric Filter Topology ProbabilityTheory
open scoped ENNReal Pointwise
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [μ.IsAddHaarMeasure]

theorem median_local_rank_test {r : ℝ} (hr : 0 < r) (hr' : r < 1)
    {f : E → ℝ} (hf : Measurable f)
    (hz : ∀ x ∈ ball (0:E) 1, r < ‖x‖ → f x = 0) :
    (∫ x, f x ∂rankLaw μ) = r*(∫ x, f (r • x) ∂rankLaw μ) := by
  have he : rankLaw μ (closedBall 0 r) = ENNReal.ofReal r := by
    rw [rankLaw,Measure.restrict_apply measurableSet_closedBall,
      inter_eq_self_of_subset_left (closedBall_subset_ball hr'),singularRadialMeasure_closedBall μ hr]
  have h : ∀ᵐ x ∂rankLaw μ, x ∉ closedBall (0:E) r → f x = 0 := by
    filter_upwards [show ∀ᵐ x ∂rankLaw μ, x ∈ ball (0:E) 1 from ae_restrict_mem measurableSet_ball]
      with x hx
    exact fun hn => hz x hx (lt_of_not_ge (fun hh => hn (mem_closedBall_zero_iff.mpr hh)))
  rw [← integral_map (measurable_const_smul r).aemeasurable hf.aestronglyMeasurable,
    median_rank_condition μ hr hr',ProbabilityTheory.cond,integral_smul_measure,
    setIntegral_eq_integral_of_ae_compl_eq_zero h,he,ENNReal.toReal_inv,ENNReal.toReal_ofReal hr.le,
    smul_eq_mul,← mul_assoc,mul_inv_cancel₀ hr.ne',one_mul]
end P21481
