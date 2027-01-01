import P21481.PlaneLogComparison
open Filter Topology
namespace P21481

theorem plane_ode_coarse {J a : ℝ → ℝ} {C : ℝ} (hc : 0 < C)
    (hj : Tendsto J atTop atTop) (ha : ∀ᶠ t in atTop, 0 < a t)
    (hl : Tendsto (fun t => Real.log (a t)/t) atTop (𝓝 0))
    (hb : ∀ᶠ t in atTop, |a t*(t-Real.log (a t))-2*J t| ≤ C*(1+a t)) :
    ∀ᶠ t in atTop, 3/2*J t ≤ t*a t ∧ t*a t ≤ 3*J t := by
  filter_upwards [hj.eventually (eventually_ge_atTop (8*C)),ha,hb,
    eventually_ge_atTop (16*C),hl.eventually (lt_mem_nhds (show -(1:ℝ)/8 < 0 by norm_num)),
    hl.eventually (gt_mem_nhds (show (0:ℝ) < 1/8 by norm_num))] with t hJ hA hB ht h1 h2
  have ht' : 0 < t := by linarith
  have hu := mul_le_mul_of_nonneg_left ht hA.le
  have hn := mul_le_mul_of_nonneg_left ((lt_div_iff₀ ht').mp h1).le hA.le
  have hp := mul_le_mul_of_nonneg_left ((div_lt_iff₀ ht').mp h2).le hA.le
  rw [abs_le] at hB
  constructor <;> linarith only [hu,hn,hp,hB,hJ,hc]
end P21481
