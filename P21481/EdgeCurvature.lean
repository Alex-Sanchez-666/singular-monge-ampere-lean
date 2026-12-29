import P21481.PowerCurvature
import Mathlib.Tactic.Linarith
namespace P21481

theorem edge_power_bound {β γ u p q : ℝ} (hu : 0 < u) (hq : q ≤ 0)
    (hb : 0 ≤ β) (hs : β*γ ≤ 1) :
    (1+γ)*(p*(-β)*u^(-β-1))^2 ≤ u^(-β)*
      (q*(-β)*u^(-β-1)+p*(-β)*(p*(-β-1)*u^(-β-1-1))) := by
  have h1 : u^(-β-1) = u^(-β-1-1)*u := by
    rw [← Real.rpow_add_one hu.ne',sub_add_cancel]
  have h2 : u^(-β) = u^(-β-1)*u := by
    rw [← Real.rpow_add_one hu.ne',sub_add_cancel]
  rw [h2,h1]
  have h3 := mul_nonneg (sub_nonneg.mpr hs) (sq_nonneg p)
  have h4 := mul_nonneg (neg_nonneg.mpr hq) hu.le
  linarith only [mul_nonneg (add_nonneg h3 h4)
    (show 0 ≤ β*(u^(-β-1-1)*u)^2 by positivity)]

theorem power_curvature_converse {γ u p q : ℝ} (hg : 0 < γ) (hu : 0 < u)
    (h : q * (-γ) * u^(-γ-1) + p * (-γ) * (p * (-γ-1) * u^(-γ-1-1)) ≤ 0) :
    (1+γ)*p^2 ≤ u*q := by
  have he : u^(-γ-1) = u^(-γ-1-1)*u := by
    rw [← Real.rpow_add_one hu.ne',sub_add_cancel]
  rw [he] at h
  apply le_of_mul_le_mul_left _ (show 0 < γ*u^(-γ-1-1) by positivity)
  linarith only [h]
end P21481
