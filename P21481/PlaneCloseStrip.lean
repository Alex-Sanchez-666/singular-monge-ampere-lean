import Mathlib.MeasureTheory.Integral.IntegralEqImproper
open MeasureTheory Set Filter Topology
namespace P21481
noncomputable section

theorem plane_close_strip {I G : ℝ → ℝ} {c : ℝ} (hc : 0 < c)
    (hi : IntegrableOn I (Ioi 0))
    (hz : Tendsto G (𝓝[>] 0) (𝓝 0)) (ht : Tendsto G atTop (𝓝 0))
    (he : ∀ a > 0, ∀ b ≥ a, c * (∫ y in Icc a b, I y) = G b - G a) :
    (∫ y in Ioi 0, I y) = 0 := by
  have h (a : ℝ) (ha : 0 < a) : c * (∫ y in Ioi a, I y) = 0 - G a := by
    have h1 := (intervalIntegral_tendsto_integral_Ioi a
      (hi.mono_set (Ioi_subset_Ioi ha.le)) tendsto_id).const_mul c
    refine tendsto_nhds_unique (h1.congr' ?_) (ht.sub_const (G a))
    filter_upwards [eventually_ge_atTop a] with b hb
    simpa only [id_eq,intervalIntegral.integral_of_le hb,integral_Icc_eq_integral_Ioc] using he a ha b hb
  let f := fun a : ℝ => (Ioi a).indicator I
  have hl : Tendsto (fun a => ∫ y, f a y) (𝓝[>] 0) (𝓝 (∫ y in Ioi 0, I y)) := by
    rw [← integral_indicator measurableSet_Ioi]
    refine tendsto_integral_filter_of_dominated_convergence
      (fun y => ‖(Ioi 0).indicator I y‖) ?_ ?_ (hi.integrable_indicator measurableSet_Ioi).norm ?_
    · filter_upwards [self_mem_nhdsWithin] with a ha
      exact ((hi.mono_set (Ioi_subset_Ioi (le_of_lt ha))).integrable_indicator measurableSet_Ioi).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with a ha
      refine Eventually.of_forall fun y => ?_
      unfold f
      by_cases hy : a < y
      · rw [indicator_of_mem (mem_Ioi.mpr hy),indicator_of_mem (mem_Ioi.mpr (lt_trans ha hy))]
      rw [indicator_of_notMem (show y ∉ Ioi a from hy),norm_zero]
      exact norm_nonneg _
    refine Eventually.of_forall fun y => tendsto_const_nhds.congr' ?_
    by_cases hy : 0 < y
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hy)] with a ha
      exact (indicator_of_mem (mem_Ioi.mpr hy) I).trans (indicator_of_mem (mem_Ioi.mpr ha) I).symm
    filter_upwards [self_mem_nhdsWithin] with a ha
    unfold f
    rw [indicator_of_notMem (show y ∉ Ioi 0 from hy),
      indicator_of_notMem (show y ∉ Ioi a from fun h' => hy (lt_trans ha h'))]
  have heq : c * (∫ y in Ioi 0, I y) = 0 - 0 := by
    refine tendsto_nhds_unique ((hl.const_mul c).congr' ?_) (hz.const_sub 0)
    filter_upwards [self_mem_nhdsWithin] with a ha
    unfold f
    rw [integral_indicator measurableSet_Ioi]
    exact h a ha
  rw [sub_zero] at heq
  exact (mul_eq_zero.mp heq).resolve_left hc.ne'

end
end P21481
