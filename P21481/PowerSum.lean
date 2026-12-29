import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Basic.Real.Basic
namespace P21481

theorem perturb_power_bound {u p q γ M τ : ℝ} (hg : 0 ≤ γ) (hu : 0 ≤ u)
    (hq : 0 ≤ q) (hM : p^2 ≤ M*q) (ht : 0 ≤ τ) (hs : (1+γ)*τ*M ≤ 1) :
    (1+γ)*(τ*p)^2 ≤ (1+τ*u)*(τ*q) := by
  calc
    _ = (1+γ)*τ^2*p^2 := by ring
    _ ≤ (1+γ)*τ^2*(M*q) := mul_le_mul_of_nonneg_left hM (by positivity)
    _ = ((1+γ)*τ*M)*(τ*q) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (hs.trans (le_add_of_nonneg_right (by positivity)))
      (by positivity)

theorem power_sum_bound {u p q v r s γ : ℝ} (hg : 0 ≤ γ) (hu : 0 < u) (hv : 0 < v)
    (hu' : (1+γ)*p^2 ≤ u*q) (hv' : (1+γ)*r^2 ≤ v*s) :
    (1+γ)*(p+r)^2 ≤ (u+v)*(q+s) := by
  apply le_of_mul_le_mul_left _ (mul_pos hu hv)
  linarith only [mul_le_mul_of_nonneg_left hu' (show 0 ≤ v*(u+v) by positivity),
    mul_le_mul_of_nonneg_left hv' (show 0 ≤ u*(u+v) by positivity),
    mul_nonneg (show 0 ≤ 1+γ by positivity) (sq_nonneg (v*p-u*r))]

theorem power_square_bound {u p q γ : ℝ} (hu : (1+γ)*p^2 ≤ u*q) :
    (1+γ/2)*(2*u*p)^2 ≤ u^2*(2*(p^2+u*q)) := by
  linarith only [mul_le_mul_of_nonneg_left hu (sq_nonneg u)]
end P21481
