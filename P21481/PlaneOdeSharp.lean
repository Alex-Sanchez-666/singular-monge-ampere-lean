import P21481.PlaneLogComparison
namespace P21481

theorem plane_ode_sharp {t a J C : ℝ} (ht : 0 < t) (hj : 0 < J) (hc : 0 < C)
    (hl : 1 ≤ Real.log t) (ha : 1 ≤ a) (hu : Real.log a ≤ 3*Real.log t)
    (hg : t*a ≤ 3*J) (hb : |a*(t-Real.log a)-2*J| ≤ C*(1+a)) :
    |a/J-2/t| ≤ (6*C+9)*Real.log t/t^2 := by
  have hp := zero_lt_one.trans_le ha
  have h1 : 0 ≤ a*Real.log a := mul_nonneg hp.le (Real.log_nonneg ha)
  have h2 := mul_le_mul_of_nonneg_left hu hp.le
  have h3 : C*(1+a) ≤ 2*C*a*Real.log t := by
    apply le_trans _ (le_mul_of_one_le_right (by positivity) hl)
    nlinarith
  have h4 : |a*t-2*J| ≤ (2*C+3)*a*Real.log t := by
    rw [abs_le] at hb ⊢
    constructor <;> linarith only [h1,h2,h3,hb]
  rw [div_sub_div _ _ hj.ne' ht.ne',mul_comm J 2,abs_div,abs_of_pos (mul_pos hj ht)]
  apply (div_le_div_of_nonneg_right h4 (by positivity : 0 ≤ J*t)).trans
  have hl' := zero_lt_one.trans_le hl
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left hg (by positivity : 0 ≤ 2*C+3)]
end P21481
