import P21481.PlaneLogComparison
open Filter Topology
namespace P21481

theorem plane_natural_scale {M : ℝ → ℝ} (hm : ∀ᶠ R in atTop, 0 < M R)
    (hg : Tendsto (fun R => Real.log (M R)/Real.log R) atTop (𝓝 2)) :
    Tendsto (fun R => M R/R) atTop atTop ∧
    Tendsto (fun R => Real.log (M R/R)/Real.log R) atTop (𝓝 1) := by
  have h : Tendsto (fun R => Real.log (M R/R)/Real.log R) atTop (𝓝 1) := by
    have hh := hg.sub (tendsto_const_nhds (x := (1:ℝ)))
    rw [show (2:ℝ)-1=1 by norm_num] at hh
    apply hh.congr'
    filter_upwards [hm,eventually_gt_atTop 1] with R hM hR
    rw [Real.log_div hM.ne' (zero_lt_one.trans hR).ne',sub_div,div_self (Real.log_pos hR).ne']
  refine ⟨?_,h⟩
  apply tendsto_atTop.2
  intro b
  filter_upwards [hm,eventually_gt_atTop 1,Real.tendsto_log_atTop.eventually
    (eventually_ge_atTop (2*Real.log (max 1 b))),
    h.eventually (lt_mem_nhds (show (1:ℝ)/2<1 by norm_num))] with R hM hR hr ht
  have hp := zero_lt_one.trans hR
  refine (le_max_right 1 b).trans ((Real.log_le_log_iff
    (zero_lt_one.trans_le (le_max_left _ _)) (div_pos hM hp)).mp ?_)
  linarith [(lt_div_iff₀ (Real.log_pos hR)).mp ht]
end P21481
