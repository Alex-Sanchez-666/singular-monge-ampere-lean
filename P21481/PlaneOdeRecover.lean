import P21481.PlaneOdeCoarse
open Filter Topology
namespace P21481

theorem plane_ode_recover {J a : ℝ → ℝ} {L K : ℝ}
    (hj : Tendsto J atTop atTop)
    (hl : Tendsto (fun t => Real.log (J t)-2*Real.log t) atTop (𝓝 L))
    (hb : ∀ᶠ t in atTop, |a t/J t-2/t| ≤ K*Real.log t/t^2) :
    Tendsto (fun t => J t/t^2) atTop (𝓝 (Real.exp L)) ∧
    Tendsto (fun t => a t/t) atTop (𝓝 (2*Real.exp L)) := by
  have he : Tendsto (fun t => J t/t^2) atTop (𝓝 (Real.exp L)) := by
    apply (Real.continuous_exp.continuousAt.tendsto.comp hl).congr'
    filter_upwards [hj.eventually (eventually_gt_atTop 0),
      eventually_gt_atTop 0] with t h ht
    change Real.exp (Real.log (J t)-2*Real.log t) = _
    rw [Real.exp_sub,Real.exp_log h,show (2:ℝ)*Real.log t = Real.log (t^2) by
      rw [Real.log_pow]; norm_num,Real.exp_log (by positivity)]
  have ht : Tendsto (fun t : ℝ => K*(Real.log t/t)) atTop (𝓝 0) := by
    simpa using Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.const_mul K
  have hr : Tendsto (fun t => t*(a t/J t)) atTop (𝓝 2) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ ht
    filter_upwards [hb,eventually_gt_atTop 0] with t h hp
    simp only [Real.norm_eq_abs]
    rw [show t*(a t/J t)-2 = t*(a t/J t-2/t) by rw [mul_sub,mul_div_cancel₀ _ hp.ne'],abs_mul,abs_of_pos hp]
    exact (mul_le_mul_of_nonneg_left h hp.le).trans_eq (by field_simp)
  refine ⟨he,(hr.mul he).congr' ?_⟩
  filter_upwards [hj.eventually (eventually_gt_atTop 0),eventually_gt_atTop 0] with t h hp
  field_simp
end P21481
