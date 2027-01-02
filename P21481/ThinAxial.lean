import P21481.ThinBounds

open MeasureTheory Measure Metric Set Filter Topology
open scoped ENNReal
namespace P21481

theorem axial_mass_formula {s p : ℝ} (hs : 0 < s) (hs' : s ≤ 1/2) :
    axialMass p s = ENNReal.ofReal
      (if p = -1 then Real.log ((1/2)/s)
       else ((1/2:ℝ)^(p+1) - s^(p+1))/(p+1)) := by
  have hi : IntegrableOn (fun t : ℝ => t ^ p) (Ioc s (1/2)) := by
    have hc : ContinuousOn (fun t : ℝ => t ^ p) (Icc s (1/2)) :=
      continuousOn_id.rpow_const fun t ht => Or.inl (hs.trans_le ht.1).ne'
    exact (hc.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have hn : 0 ≤ᵐ[volume.restrict (Ioc s (1/2))] fun t : ℝ => t ^ p := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact Real.rpow_nonneg (hs.trans ht.1).le _
  rw [axialMass, Measure.restrict_congr_set Ioo_ae_eq_Ioc,
    ← ofReal_integral_eq_lintegral_ofReal hi hn, ← intervalIntegral.integral_of_le hs']
  split_ifs with h
  · simp only [h,Real.rpow_neg_one,integral_inv_of_pos hs (by norm_num : (0:ℝ)<1/2)]
  · rw [integral_rpow (Or.inr ⟨h, by
      rw [uIcc_of_le hs']
      exact fun h0 => hs.not_ge h0.1⟩)]

theorem axial_log_lower {s p : ℝ} (hs : 0 < s) (hs' : s ≤ 1/2) (hp : p ≤ -1) :
    ENNReal.ofReal (Real.log ((1/2)/s)) ≤ axialMass p s := by
  have h := axial_mass_formula (p := -1) hs hs'
  rw [ite_eq_left rfl] at h
  rw [← h]
  apply setLIntegral_mono' measurableSet_Ioo
  intro t ht
  exact ENNReal.ofReal_le_ofReal
    (Real.rpow_le_rpow_of_exponent_ge (hs.trans ht.1) (by linarith [ht.2]) hp)

theorem thin_log_diverges :
    Tendsto (fun s : ℝ => Real.log ((1/2)/s)) (𝓝[>] 0) atTop := by
  apply Filter.tendsto_atTop.2
  intro b
  filter_upwards [Real.tendsto_log_nhdsGT_zero.eventually
    (eventually_le_atBot (Real.log (1/2) - b)), self_mem_nhdsWithin] with s h hs
  rw [Real.log_div (by norm_num) (show 0 < s from hs).ne']
  change Real.log s ≤ Real.log (1/2) - b at h
  linarith
end P21481
