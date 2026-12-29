import P21481.PowerSum
namespace P21481

theorem collar_square_bound {a k p q R r s γ τ : ℝ}
    (hg : 0 ≤ γ) (ha : 0 < a) (hk : 0 < k) (hR : 0 < R)
    (hp : (1+γ)*p^2 ≤ k*q) (hr : (1+γ/2)*r^2 ≤ R*s) (ht : 0 < τ) :
    (1+γ/2)*(2*(a+τ*k)*(τ*p)+τ^2*r)^2 ≤
      ((a+τ*k)^2+τ^2*R)*(2*((τ*p)^2+(a+τ*k)*(τ*q))+τ^2*s) := by
  apply power_sum_bound (by positivity) (by positivity) (by positivity)
  · apply power_square_bound
    have hq : 0 ≤ q := nonneg_of_mul_nonneg_right
      (le_trans (by positivity) hp) hk
    linarith only [mul_le_mul_of_nonneg_left hp (sq_nonneg τ),
      show 0 ≤ a*τ*q by positivity]
  · linarith only [mul_le_mul_of_nonneg_left hr (sq_nonneg (τ^2))]
end P21481
