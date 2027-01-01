import P21481.LogGrowthOfBounds
open Filter Topology
namespace P21481

theorem log_limit_two {M : ℝ → ℝ}
    (hl : ∀ p : ℝ, 0 < p → p < 2 → ∀ᶠ R in atTop, R^p < M R)
    (hu : ∀ p : ℝ, 2 < p → ∀ᶠ R in atTop, M R ≤ R^p) :
    Tendsto (fun R => Real.log (M R)/Real.log R) atTop (𝓝 2) := by
  refine tendsto_order.2 ⟨?_,?_⟩
  · intro a ha
    obtain ⟨p,hp,hp'⟩ := exists_between (max_lt (by norm_num : (0:ℝ) < 2) ha)
    filter_upwards [eventually_gt_atTop 1,hl p (max_lt_iff.mp hp).1 hp'] with R hr h
    have hr' := zero_lt_one.trans hr
    have hlog := Real.log_lt_log (Real.rpow_pos_of_pos hr' _) h
    rw [Real.log_rpow hr'] at hlog
    exact (max_lt_iff.mp hp).2.trans ((lt_div_iff₀ (Real.log_pos hr)).mpr hlog)
  intro a ha
  obtain ⟨p,hp,hp'⟩ := exists_between ha
  filter_upwards [eventually_gt_atTop 1,hl 1 one_pos (by norm_num),hu p hp] with R hr h h'
  have hr' := zero_lt_one.trans hr
  have hlog := Real.log_le_log ((Real.rpow_pos_of_pos hr' _).trans h) h'
  rw [Real.log_rpow hr'] at hlog
  exact ((div_le_iff₀ (Real.log_pos hr)).mpr hlog).trans_lt hp'

end P21481
