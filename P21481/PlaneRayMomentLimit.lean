import P21481.PlaneMomentContinuous
import P21481.PlaneMomentFloor
import P21481.PlaneBalanceLimit
open MeasureTheory Set Filter Topology
namespace P21481

theorem plane_ray_moment_limit {q : ℝ → ℝ} (hm : Monotone q) (hq : Continuous q)
    (hp : PlaneRayGrowth q) (hn : PlaneRayGrowth (fun x => -q (-x)))
    {B : ℝ} (hb : 0 < B) (hl : ∀ᶠ P in atTop, P ≤ B*q P*Real.log P)
    {C : ℝ} (hC : 0 < C)
    (he : ∀ᶠ P in atTop, |planeA q P*Real.log (P/planeA q P) -
      2*(∫ s in Ioc 1 P, planeA q s/s)| ≤ C*(1+planeA q P)) :
    ∃ b > (0:ℝ), Tendsto (fun P => planeA q P/Real.log P) atTop (𝓝 (2*b)) := by
  obtain ⟨M,hM,hg⟩ := plane_axis_quadratic hm hq hp hn
  obtain ⟨_,_,ha⟩ := plane_moment_scales hm hq hp hn
  obtain ⟨c,hc,hf⟩ := plane_moment_floor hm hq hp hn hb hl
  exact plane_balance_limit (plane_moment_continuous hq hM hg) (ha.mono fun _ h => h.1)
    (plane_axial_pair hm hq hp hn).1 hc hC hf he
end P21481
