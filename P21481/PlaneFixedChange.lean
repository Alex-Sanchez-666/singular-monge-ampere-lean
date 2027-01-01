import P21481.PlaneCrossHeight
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
open MeasureTheory Set
namespace P21481

theorem plane_fixed_change {c R P : ℝ} (hc : 0 < c) (hr : 0 < R) (hp : R ≤ P)
    (A : ℝ → ℝ) :
    (∫ y in Ioc (planeCrossHeight c R) (planeCrossHeight c P),
      A (Real.sqrt (4*c*y))/y) = 2 * ∫ s in Ioc R P, A s/s := by
  have hb : planeCrossHeight c R ≤ planeCrossHeight c P := by
    unfold planeCrossHeight
    gcongr
  have h := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
    (a := R) (b := P) (f := planeCrossHeight c) (f' := fun x => 2*x/(4*c))
    (g := fun y => A (Real.sqrt (4*c*y))/y)
    (by unfold planeCrossHeight; fun_prop)
    (fun x _ => by
      change HasDerivAt (fun t : ℝ => t^2/(4*c)) (2*x/(4*c)) x
      simpa using ((hasDerivAt_pow 2 x).div_const (4*c)))
    (fun x hx => by
      have hx' := hr.trans (show R < x by simpa [min_eq_left hp] using hx.1)
      positivity)
  rw [intervalIntegral.integral_of_le hp,intervalIntegral.integral_of_le hb] at h
  rw [← h,← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro x hx
  have hx' := hr.trans hx.1
  simp only [Function.comp_apply,planeCrossHeight,mul_div_cancel₀ _ (by positivity : 4*c ≠ 0),
    Real.sqrt_sq hx'.le]
  field_simp
end P21481
