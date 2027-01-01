import P21481.PlaneOdeRecover
import P21481.PlaneOdeLogBounds
import P21481.PlaneOdeBarrier
import P21481.PlaneOdeSharp
open Filter Topology
namespace P21481

theorem plane_ode_asymptotic {J a : ℝ → ℝ} {C : ℝ} (hc : 0 < C)
    (hd : ∀ᶠ t in atTop, HasDerivAt J (a t) t) (hj : Tendsto J atTop atTop)
    (ha : ∀ᶠ t in atTop, 0 < a t)
    (hl : Tendsto (fun t => Real.log (a t)/t) atTop (𝓝 0))
    (hb : ∀ᶠ t in atTop, |a t*(t-Real.log (a t))-2*J t| ≤ C*(1+a t)) :
    ∃ b > (0:ℝ), Tendsto (fun t => J t/t^2) atTop (𝓝 b) ∧
      Tendsto (fun t => a t/t) atTop (𝓝 (2*b)) := by
  have hg := plane_ode_coarse hc hj ha hl hb
  have hu := plane_ode_log_bounds hd hj ha hg
  have hs : ∀ᶠ t in atTop, |a t/J t-2/t| ≤ (6*C+9)*Real.log t/t^2 := by
    filter_upwards [eventually_gt_atTop 0,hj.eventually (eventually_gt_atTop 0),
      Real.tendsto_log_atTop.eventually (eventually_ge_atTop 1),hu,hg,hb] with t ht hJ h hU hG hB
    exact plane_ode_sharp ht hJ hc h hU.1 hU.2 hG.2 hB
  have he : ∀ᶠ t in atTop, HasDerivAt (fun s => Real.log (J s)-2*Real.log s)
      (a t/J t-2/t) t := by
    filter_upwards [hd,hj.eventually (eventually_gt_atTop 0),eventually_gt_atTop 0]
      with t h hJ ht
    rw [div_eq_mul_inv (2:ℝ) t]
    exact (h.log hJ.ne').sub ((Real.hasDerivAt_log ht.ne').const_mul 2)
  obtain ⟨L,hL⟩ := plane_ode_barrier he hs
  exact ⟨Real.exp L,Real.exp_pos _,plane_ode_recover hj hL hs⟩
end P21481
