import P21481.LogGrowthOfBounds
open Filter Topology
namespace P21481

theorem power_upper_of_log {a : ℝ → ℝ} {C δ : ℝ} (hc : 0 < C) (hδ : 0 < δ)
    (ha : ∀ᶠ t in atTop, a t ^ 2 ≤ C*t*(1+Real.log t)) :
    ∀ᶠ t : ℝ in atTop, a t ≤ t^(1/2+δ) := by
  filter_upwards [ha,eventually_gt_atTop 1,
    (tendsto_rpow_atTop hδ).eventually (eventually_ge_atTop (C*(1+1/δ)))] with t ht ht1 hb
  have ht' := zero_lt_one.trans ht1
  have hp := Real.rpow_pos_of_pos ht' δ
  have hl := Real.log_le_sub_one_of_pos hp
  rw [Real.log_rpow ht'] at hl
  have h : 1+Real.log t ≤ (1+1/δ)*t^δ := by
    rw [add_mul,one_mul,one_div,inv_mul_eq_div]
    have h1 : 1 ≤ t^δ := (Real.one_lt_rpow ht1 hδ).le
    linarith [(le_div_iff₀ hδ).mpr (show Real.log t * δ ≤ t^δ by linarith)]
  apply le_of_sq_le_sq _ (by positivity)
  refine ht.trans ((mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ C*t)).trans ?_)
  calc
    _ = C*(1+1/δ)*(t*t^δ) := by ring
    _ ≤ t^δ*(t*t^δ) := mul_le_mul_of_nonneg_right hb (by positivity)
    _ = (t^(1/2+δ))^2 := by
      rw [← Real.rpow_mul_natCast ht'.le,show (1/2+δ)*((2:ℕ):ℝ) = 1+(δ+δ) by push_cast; ring,
        Real.rpow_add ht',Real.rpow_one,Real.rpow_add ht']
      ring

end P21481
