import P21481.ProfileLongSubsequence
import Mathlib.Analysis.SpecialFunctions.Log.Basic
open Filter Topology
namespace P21481

theorem growth_of_power_limit {M : ℝ → ℝ} {p c : ℝ} (hc : 0 < c)
    (h : Tendsto (fun R => M R/R^p) atTop (𝓝 c)) :
    (∀ᶠ R : ℝ in atTop, (c/2)*R^p ≤ M R ∧ M R ≤ (2*c)*R^p) ∧
    Tendsto (fun R => Real.log (M R) / Real.log R) atTop (𝓝 p) := by
  have hb : ∀ᶠ R : ℝ in atTop, (c/2)*R^p ≤ M R ∧ M R ≤ (2*c)*R^p := by
    filter_upwards [eventually_gt_atTop 0,h.eventually (eventually_gt_nhds (half_lt_self hc)),
      h.eventually (eventually_lt_nhds (show c < 2*c by linarith))] with R hr hl hu
    have hp := Real.rpow_pos_of_pos hr p
    exact ⟨(le_div_iff₀ hp).mp hl.le,(div_le_iff₀ hp).mp hu.le⟩
  refine ⟨hb,?_⟩
  have ht := (h.log hc.ne').mul Real.tendsto_log_atTop.inv_tendsto_atTop
  have ht' := ht.add_const p
  rw [mul_zero,zero_add] at ht'
  refine ht'.congr' ?_
  filter_upwards [eventually_gt_atTop 1,hb] with R hr hR
  have hr' := zero_lt_one.trans hr
  have hp := Real.rpow_pos_of_pos hr' p
  have hm : 0 < M R := (mul_pos (half_pos hc) hp).trans_le hR.1
  have hl := Real.log_pos hr
  change Real.log (M R/R^p) * (Real.log R)⁻¹ + p = _
  rw [Real.log_div hm.ne' hp.ne',Real.log_rpow hr']
  field_simp
  ring

end P21481
