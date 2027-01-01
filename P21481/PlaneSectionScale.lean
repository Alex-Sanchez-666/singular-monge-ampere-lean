import P21481.PlaneNaturalScale
open Filter Topology Real
namespace P21481

theorem plane_section_scale :
    Tendsto (fun t : ℝ => √(t*log t)) atTop atTop ∧
    Tendsto (fun t : ℝ => log t / log (√(t*log t))) atTop (𝓝 2) := by
  refine ⟨Real.tendsto_sqrt_atTop.comp
    (tendsto_id.atTop_mul_atTop₀ Real.tendsto_log_atTop),?_⟩
  have h : Tendsto (fun t : ℝ => log (log t)/log t) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp Real.tendsto_log_atTop
  have h' := (tendsto_const_nhds (x := (2:ℝ))).div
    ((tendsto_const_nhds (x := (1:ℝ))).add h) (by norm_num)
  rw [add_zero,div_one] at h'
  apply h'.congr'
  filter_upwards [eventually_gt_atTop 1] with t ht
  have ht' := zero_lt_one.trans ht
  have hl := Real.log_pos ht
  simp only [Pi.div_apply]
  rw [Real.log_sqrt (by positivity),Real.log_mul ht'.ne' hl.ne',
    show (1:ℝ)+log (log t)/log t = (log t+log (log t))/log t by
      rw [add_div,div_self hl.ne']]
  rw [div_div_eq_mul_div,div_div_eq_mul_div,mul_comm]

theorem plane_section_units {t : ℝ} (ht : 1 < t) :
    √(t*log t) * √(t/log t) = t := by
  have ht' := zero_lt_one.trans ht
  have hl := Real.log_pos ht
  rw [← Real.sqrt_mul (by positivity),show t*log t*(t/log t) = t^2 by field_simp,
    Real.sqrt_sq ht'.le]
end P21481
