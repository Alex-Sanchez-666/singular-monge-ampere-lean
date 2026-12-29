import P21481.EdgeCurvature
namespace P21481

/-- The smooth amplitude contributes two error terms after multiplication
by the square of the defining function. -/
theorem amplitude_curvature {a u p q A r s : ℝ}
    (hu : 0 < u) (hA : 0 ≤ A) (hq : q ≤ 0)
    (he : 2*a*p*(u*r)+u^2*s ≤ A*a*(1-a)*(p^2-u*q)) :
    (q*a*u^(a-1)+p*a*(p*(a-1)*u^(a-1-1)))*A +
      2*(p*a*u^(a-1))*r + u^a*s ≤ 0 := by
  have h1 : u^(a-1) = u^(a-1-1)*u := by
    rw [← Real.rpow_add_one hu.ne',sub_add_cancel]
  have h2 : u^a = u^(a-1)*u := by
    rw [← Real.rpow_add_one hu.ne',sub_add_cancel]
  rw [h2,h1]
  linarith only [mul_le_mul_of_nonneg_left he (show 0 ≤ u^(a-1-1) by positivity),
    mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ A*a^2*u^(a-1-1)*u by positivity) hq]

theorem amplitude_error {a u p q A r s ε M : ℝ}
    (ha : 0 ≤ a) (ha' : a ≤ 1) (hu : 0 < u) (hq : q ≤ 0)
    (hε : 0 < ε) (hM : 0 < M) (hsmall : 4*M*ε ≤ A*a*(1-a))
    (hr : (u*r)^2 ≤ (M*ε)^2*(p^2-u*q))
    (hs : u^2*s ≤ 2*M*ε*(p^2-u*q)) :
    2*a*p*(u*r)+u^2*s ≤ A*a*(1-a)*(p^2-u*q) := by
  have hx := mul_nonpos_of_nonneg_of_nonpos hu.le hq
  have hx' : 0 ≤ p^2-u*q := sub_nonneg.mpr (hx.trans (sq_nonneg _))
  have h1 : p*(u*r) ≤ M*ε*(p^2-u*q) := by
    apply le_of_mul_le_mul_left _ (show 0 < 2*M*ε by positivity)
    linarith only [hr,sq_nonneg (M*ε*p-u*r),
      mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (M*ε)) hx]
  linarith only [mul_le_mul_of_nonneg_left h1 ha,hs,
    mul_le_mul_of_nonneg_right hsmall hx',
    mul_le_mul_of_nonneg_right ha' (show 0 ≤ M*ε*(p^2-u*q) by positivity)]
end P21481
