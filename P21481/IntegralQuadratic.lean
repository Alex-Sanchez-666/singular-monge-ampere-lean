import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
open Set MeasureTheory
namespace P21481

theorem radial_quadratic {u p q : ℝ} (hu : 0 < u) (h : p^2 ≤ u*q) (t : ℝ) :
    2*t*p ≤ t^2*u+q := by
  apply le_of_mul_le_mul_left _ hu
  linarith only [h,sq_nonneg (t*u-p)]

theorem integral_quadratic {u p q : ℝ → ℝ}
    (hu : IntervalIntegrable u volume 0 1)
    (hp : IntervalIntegrable p volume 0 1)
    (hq : IntervalIntegrable q volume 0 1)
    (ha : ∀ x ∈ Icc (0:ℝ) 1, 0 < u x ∧ (p x)^2 ≤ u x*q x)
    (hb : 0 < ∫ x in (0:ℝ)..1, u x) :
    (∫ x in (0:ℝ)..1, p x)^2 ≤ (∫ x in (0:ℝ)..1, u x)*(∫ x in (0:ℝ)..1, q x) := by
  let U := ∫ x in (0:ℝ)..1, u x
  let P := ∫ x in (0:ℝ)..1, p x
  let t := P / U
  have h := intervalIntegral.integral_mono_on zero_le_one (hp.const_mul (2*t))
    ((hu.const_mul (t^2)).add hq)
    (fun x hx => radial_quadratic (ha x hx).1 (ha x hx).2 t)
  rw [intervalIntegral.integral_add (hu.const_mul (t^2)) hq,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul] at h
  change 2*t*P ≤ t^2*U + _ at h
  change P^2 ≤ U*_
  have ht : t*U = P := div_mul_cancel₀ _ hb.ne'
  rw [← ht] at h ⊢
  linarith only [mul_le_mul_of_nonneg_left h (show 0 ≤ U from hb.le)]
end P21481
