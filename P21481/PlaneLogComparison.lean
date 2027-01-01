import P21481.PlaneAxisProfile
open Filter Topology
namespace P21481

theorem plane_log_comparison {f g R : ℝ → ℝ} {a b l : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hr : Tendsto R atTop atTop)
    (hg : ∀ᶠ p in atTop, 0 < g p)
    (hl : Tendsto (fun p => Real.log (g p)/Real.log (R p)) atTop (𝓝 l))
    (hc : ∀ᶠ p in atTop, g p ≤ a*f p ∧ f p ≤ b*g p) :
    Tendsto (fun p => Real.log (f p)/Real.log (R p)) atTop (𝓝 l) := by
  have h1 : Tendsto (fun p => Real.log a / Real.log (R p)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp hr)
  have h2 : Tendsto (fun p => Real.log b / Real.log (R p)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp hr)
  have hlo := hl.sub h1
  have hup := h2.add hl
  rw [sub_zero] at hlo
  rw [zero_add] at hup
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hup ?_ ?_
  · filter_upwards [hg,hc,hr.eventually (eventually_gt_atTop 1)] with p hp h hR
    have hf := pos_of_mul_pos_right (hp.trans_le h.1) ha.le
    have h3 := Real.log_le_log hp h.1
    rw [Real.log_mul ha.ne' hf.ne'] at h3
    rw [← sub_div]
    exact div_le_div_of_nonneg_right (by linarith) (Real.log_pos hR).le
  filter_upwards [hg,hc,hr.eventually (eventually_gt_atTop 1)] with p hp h hR
  have hf := pos_of_mul_pos_right (hp.trans_le h.1) ha.le
  have h3 := Real.log_le_log hf h.2
  rw [Real.log_mul hb.ne' hp.ne'] at h3
  rw [← add_div]
  exact div_le_div_of_nonneg_right h3 (Real.log_pos hR).le
end P21481
