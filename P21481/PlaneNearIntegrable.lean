import P21481.PlaneGreenClassical
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
open MeasureTheory Set Filter Topology
namespace P21481
noncomputable section


theorem plane_near_integrable {L b C : ℝ} (hb : 0 ≤ b) {f : ℝ × ℝ → ℝ}
    (hc : ∀ y : ℝ, 0 < y → ∀ p : ℝ, ContinuousAt f (y,p))
    (he : ∀ y ∈ Ioc (0:ℝ) b, (∫ p in Icc (-L) L, |f (y,p)|) ≤ C/Real.sqrt y) :
    Integrable f ((volume.restrict (Ioc 0 b)).prod (volume.restrict (Icc (-L) L))) := by
  have hm : AEStronglyMeasurable f
      ((volume.restrict (Ioc 0 b)).prod (volume.restrict (Icc (-L) L))) := by
    rw [Measure.prod_restrict]
    have h : ContinuousOn f (Ioc 0 b ×ˢ Icc (-L) L) :=
      fun z hz => (hc z.1 hz.1.1 z.2).continuousWithinAt
    exact h.aestronglyMeasurable (measurableSet_Ioc.prod measurableSet_Icc)
  rw [integrable_prod_iff hm]
  constructor
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
    have h : Continuous (fun p => f (y,p)) := continuous_iff_continuousAt.mpr fun p =>
      (hc y hy.1 p).comp (continuousAt_const.prodMk continuousAt_id)
    exact h.continuousOn.integrableOn_compact isCompact_Icc
  have hi : Integrable (fun y : ℝ => y ^ (-(1/2) : ℝ)) (volume.restrict (Ioc 0 b)) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hb).mp
      (intervalIntegral.intervalIntegrable_rpow' (by norm_num))
  apply (hi.const_mul C).mono' hm.norm.integral_prod_right'
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
  rw [Real.norm_of_nonneg (integral_nonneg (fun _ => norm_nonneg _)),
    Real.rpow_neg hy.1.le,← Real.sqrt_eq_rpow,← div_eq_mul_inv]
  simpa only [Real.norm_eq_abs] using he y hy

end
end P21481
