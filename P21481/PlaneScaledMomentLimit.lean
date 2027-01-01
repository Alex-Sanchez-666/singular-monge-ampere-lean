import P21481.PlaneMomentDct
import P21481.PlaneMomentDilation
import P21481.PlaneMomentDomination
open Filter Topology
namespace P21481

theorem plane_scaled_moment_limit {q P : ℝ → ℝ} (hq : Continuous q)
    (hp : PlaneRayGrowth q) (hn : PlaneRayGrowth (fun x => -q (-x)))
    (ht : Tendsto P atTop atTop)
    (hl : ∀ u : ℝ, Tendsto (fun R => q (P R*u)/R) atTop (𝓝 (u/2))) :
    Tendsto (fun R => P R/R*planeA q (P R)) atTop
      (𝓝 (planeA (fun u => u/2) 1)) := by
  have hc (R : ℝ) : Continuous (fun u => q (P R*u)/R) := by fun_prop
  apply (plane_moment_dct hc (plane_moment_domination hp hn ht hl) hl).congr'
  filter_upwards [ht.eventually (eventually_gt_atTop 0)] with R hR
  exact plane_moment_dilation hR q R
end P21481
