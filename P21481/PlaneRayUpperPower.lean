import P21481.PlaneRayGrowth
open Filter Topology
namespace P21481

theorem plane_ray_upper_power {q : ℝ → ℝ} (h : PlaneRayGrowth q) :
    ∀ᶠ s in atTop, q s ≤ s^((9:ℝ)/8) := by
  filter_upwards [eventually_gt_atTop 1,h.1.eventually (eventually_gt_atTop 0),
    h.2.2.eventually (gt_mem_nhds (show (1:ℝ) < 9/8 by norm_num))] with s hs hq he
  have hs' := zero_lt_one.trans hs
  apply (Real.log_le_log_iff hq (by positivity)).mp
  rw [Real.log_rpow hs']
  exact ((div_lt_iff₀ (Real.log_pos hs)).mp he).le
end P21481
