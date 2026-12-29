import P21481.AngularSizeBounds
namespace P21481

theorem scaled_norm_comparison {r L d U f A g c C M : ℝ}
    (hr : 0 ≤ r) (hL : 0 < L) (hd : 0 < d) (hd' : d ≤ 1)
    (hu : 0 ≤ U) (hu' : U ≤ 1) (hf : 0 ≤ f) (hf' : f ≤ M)
    (ha : 0 ≤ A) (hc : 0 < c)
    (hg : c ≤ d^2*g ∧ d^2*g ≤ C) (he : r^2 = L^2*(g+A*U*f^2)) :
    Real.sqrt c*(L/d) ≤ r ∧ r ≤ Real.sqrt (C+A*M^2)*(L/d) := by
  have h1 : d^2*(A*U*f^2) ≤ A*M^2 := by
    apply le_trans (mul_le_of_le_one_left (by positivity) (pow_le_one₀ hd.le hd'))
    exact mul_le_mul (mul_le_of_le_one_right ha hu') (pow_le_pow_left₀ hf hf' _) (by positivity) ha
  have h2 : c ≤ d^2*(g+A*U*f^2) := by rw [mul_add]; exact hg.1.trans (le_add_of_nonneg_right (by positivity))
  have h3 : d^2*(g+A*U*f^2) ≤ C+A*M^2 := by rw [mul_add]; exact add_le_add hg.2 h1
  constructor
  · apply le_of_sq_le_sq _ hr
    rw [mul_pow,Real.sq_sqrt hc.le,div_pow,he,← mul_div_assoc,div_le_iff₀ (by positivity)]
    convert mul_le_mul_of_nonneg_right h2 (sq_nonneg L) using 1; ring
  · apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt (hc.le.trans (h2.trans h3)),div_pow,he,← mul_div_assoc,le_div_iff₀ (by positivity)]
    convert mul_le_mul_of_nonneg_right h3 (sq_nonneg L) using 1; ring
end P21481
