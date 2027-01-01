import P21481.GrowthOfPowerLimit
open Filter Topology
namespace P21481

theorem log_growth_of_bounds {M : ℝ → ℝ} {p a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h : ∀ᶠ R : ℝ in atTop, a*R^p ≤ M R ∧ M R ≤ b*R^p) :
    Tendsto (fun R => Real.log (M R) / Real.log R) atTop (𝓝 p) := by
  have lim (c : ℝ) (hc : 0 < c) :
      Tendsto (fun R : ℝ => Real.log (c*R^p)/Real.log R) atTop (𝓝 p) := by
    have h0 := (tendsto_const_nhds (x:=Real.log c)).mul Real.tendsto_log_atTop.inv_tendsto_atTop
    have h1 := h0.add_const p
    rw [mul_zero,zero_add] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop 1] with R hr
    have hr' := zero_lt_one.trans hr
    have hl := Real.log_pos hr
    change Real.log c * (Real.log R)⁻¹ + p = _
    rw [Real.log_mul hc.ne' (Real.rpow_pos_of_pos hr' _).ne',Real.log_rpow hr']
    field_simp
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (lim a ha) (lim b hb)
  · filter_upwards [h,eventually_gt_atTop 1] with R hr hR
    exact div_le_div_of_nonneg_right (Real.log_le_log (by positivity) hr.1) (Real.log_pos hR).le
  filter_upwards [h,eventually_gt_atTop 1] with R hr hR
  exact div_le_div_of_nonneg_right (Real.log_le_log
    ((mul_pos ha (Real.rpow_pos_of_pos (zero_lt_one.trans hR) p)).trans_le hr.1) hr.2)
    (Real.log_pos hR).le

end P21481
