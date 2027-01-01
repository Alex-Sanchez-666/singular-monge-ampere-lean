import P21481.PlaneMomentPair
import P21481.PlaneKernelBandLower
import P21481.PlaneAxisIntegrable
open MeasureTheory Set Filter
namespace P21481

theorem plane_moment_lower {q : ℝ → ℝ} (hm : Monotone q) {P : ℝ} (hp : 0 < P)
    (hi : Integrable (fun p => deriv (planeK (P^2)) p * q p)) :
    q P - q (-P) ≤ 324 * P * planeA q P := by
  obtain ⟨hf,he⟩ := plane_moment_pair hp hi
  let a := 1/(162*P^2) * (q P - q (-P))
  have h : (∫ p in Icc P (2*P), a) ≤ ∫ p, planeMomentPair q P p := by
    apply le_trans _ (setIntegral_le_integral (s := Icc P (2*P)) hf
      (Eventually.of_forall (plane_moment_pair_nonneg hm hp)))
    apply integral_mono_ae (continuous_const.continuousOn.integrableOn_compact isCompact_Icc)
      hf.integrableOn
    filter_upwards [ae_restrict_mem measurableSet_Icc] with p h
    have hk := plane_kernel_band_lower hp h
    exact mul_le_mul hk (sub_le_sub (hm h.1) (hm (neg_le_neg h.1)))
      (sub_nonneg.mpr (hm (neg_le_self hp.le))) (le_trans (by positivity) hk)
  rw [he,setIntegral_const,Real.volume_real_Icc_of_le (by linarith : P ≤ 2*P),smul_eq_mul] at h
  unfold a at h
  field_simp at h
  linarith

theorem plane_axis_moment_pos {U X Y : ℝ × ℝ → ℝ} {T : ℝ → ℝ → ℝ}
    (h : PlaneCoordinates U X Y T) {K : ℝ} (hk : 0 ≤ K)
    (hi : ∀ p v, |T p v| ≤ K*(1+|p|+|v|)^2)
    {P : ℝ} (hp : 1 ≤ P) : 0 < planeA (fun p => T p 0) P := by
  have hp' := zero_lt_one.trans_le hp
  have hl := plane_moment_lower (plane_trace_mono h) hp' (plane_axis_integrable h hk hi hp)
  exact pos_of_mul_pos_right ((sub_pos.mpr (plane_trace_strict h
    (show -P < P by linarith))).trans_le hl) (by positivity)
end P21481
