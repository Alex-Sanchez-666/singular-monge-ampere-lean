import P21481.PlaneHeightIntegral
import Mathlib.MeasureTheory.Integral.Prod
open MeasureTheory Set Filter
namespace P21481

theorem plane_height_budget {Y M : ℝ} (hy : 0 < Y) {f : ℝ × ℝ → ℝ}
    (hm : AEStronglyMeasurable f ((volume.restrict (Ioc 0 Y)).prod volume))
    (hb : ∀ y ∈ Ioc 0 Y, Integrable (fun p => f (y,p)) ∧
      (∫ p, ‖f (y,p)‖) ≤ M/Real.sqrt y) :
    Integrable f ((volume.restrict (Ioc 0 Y)).prod volume) ∧
    |∫ z, f z ∂((volume.restrict (Ioc 0 Y)).prod volume)| ≤ M*(2*Real.sqrt Y) := by
  have h := plane_height_integral (Real.sqrt_nonneg Y) M
  rw [Real.sq_sqrt hy.le] at h
  have he : ∀ᵐ y ∂volume.restrict (Ioc 0 Y), ‖∫ p, ‖f (y,p)‖‖ ≤ M/Real.sqrt y := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy'
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    exact (hb y hy').2
  have hi : Integrable f ((volume.restrict (Ioc 0 Y)).prod volume) := by
    rw [integrable_prod_iff hm]
    refine ⟨?_,h.1.mono' hm.norm.integral_prod_right' he⟩
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy'
    exact (hb y hy').1
  refine ⟨hi,?_⟩
  rw [← Real.norm_eq_abs,← h.2]
  apply (norm_integral_le_integral_norm _).trans
  rw [integral_prod _ hi.norm]
  exact (Real.le_norm_self _).trans (norm_integral_le_of_norm_le h.1 he)
end P21481
