import P21481.PlaneRayGrowth
import P21481.PlaneLogComparison
open Filter Topology
namespace P21481

theorem plane_ray_exponent {g X M q : ℝ → ℝ} (hs : ∀ x y, g x + X x*(y-x) ≤ g y)
    (hz : g 0 = 0) (hm : ∀ᶠ r in atTop, 0 < M r)
    (hg : ∀ a : ℝ, Tendsto (fun r => g (a*r)/M r) atTop (𝓝 (a^2)))
    (hl : Tendsto (fun r => Real.log (M r)/Real.log r) atTop (𝓝 2))
    (hi : ∀ p, X (q p) = p) (hq : Monotone q) : PlaneRayGrowth q := by
  obtain ⟨ht,hb,hc⟩ := plane_ray_bounds hs hz hm hg hi hq
  refine ⟨ht,hb,?_⟩
  have h1 := plane_log_comparison (f := fun p => p*q p) (g := fun p => M (q p))
    (by norm_num : (0:ℝ) < 2) (by norm_num : (0:ℝ) < 3) ht (ht.eventually hm) (hl.comp ht) hc
  have h2 := (h1.sub_const 1).inv₀ (by norm_num : (2:ℝ)-1 ≠ 0)
  norm_num at h2
  refine h2.congr' ?_
  filter_upwards [eventually_gt_atTop 0,ht.eventually (eventually_gt_atTop 1)] with p hp hq'
  have hpos := Real.log_pos hq'
  rw [Real.log_mul hp.ne' (zero_lt_one.trans hq').ne',add_div,div_self hpos.ne',
    add_sub_cancel_right,inv_div]
end P21481
