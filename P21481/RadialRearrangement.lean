import P21481.RadialBounds
open MeasureTheory Metric Set Filter Topology
open scoped RealInnerProductSpace ENNReal
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Nontrivial E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [μ.IsAddHaarMeasure]

theorem radial_rearrangement {A : Set E} (hA : MeasurableSet A) {r : ℝ} (hr : 0 < r)
    (hv : μ A = μ (ball (0:E) r)) :
    singularRadialMeasure μ A ≤ ENNReal.ofReal r := by
  let B := ball (0:E) r
  let d := (Module.finrank ℝ E : ℝ)
  have hd : 1 ≤ d := by unfold d; exact_mod_cast (show 1 ≤ Module.finrank ℝ E from Module.finrank_pos)
  let c := (d * μ.real (ball (0:E) 1))⁻¹
  have hc : 0 ≤ c := by unfold c d; positivity
  have hb : MeasurableSet B := measurableSet_ball
  have he : μ (A \ B) = μ (B \ A) := by
    have hf : μ (A ∩ B) ≠ ⊤ := ne_top_of_le_ne_top measure_ball_ne_top
      (measure_mono (show A ∩ B ⊆ ball 0 r from inter_subset_right))
    have heq : μ (A ∩ B) + μ (A \ B) = μ (A ∩ B) + μ (B \ A) := by
      rw [measure_inter_add_sdiff _ hb,inter_comm A B,measure_inter_add_sdiff _ hA,hv]
    have h := congrArg (fun z => z - μ (A ∩ B)) heq
    simpa only [ENNReal.add_sub_cancel_left hf] using h
  have hout : singularRadialMeasure μ (A \ B) ≤ ENNReal.ofReal (c * r^(1-d)) * μ (A \ B) := by
    rw [singularRadialMeasure,withDensity_apply _ (hA.diff hb),← setLIntegral_const]
    apply setLIntegral_mono' (hA.diff hb)
    intro x hx
    have h : r ≤ ‖x‖ := le_of_not_gt fun h => hx.2 (mem_ball_zero_iff.mpr h)
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hr h (sub_nonpos.mpr hd)) hc)
  have hin : ENNReal.ofReal (c * r^(1-d)) * μ (B \ A) ≤ singularRadialMeasure μ (B \ A) := by
    rw [singularRadialMeasure,withDensity_apply _ (hb.diff hA),← setLIntegral_const]
    apply lintegral_mono_ae
    have hn : ∀ᵐ x ∂μ, x ≠ 0 := by simp [ae_iff]
    filter_upwards [ae_restrict_mem (hb.diff hA),ae_restrict_of_ae hn] with x hx hx0
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos (norm_pos_iff.mpr hx0)
        (mem_ball_zero_iff.mp hx.1).le (sub_nonpos.mpr hd)) hc)
  rw [he] at hout
  rw [← singularRadialMeasure_ball μ hr]
  change _ ≤ singularRadialMeasure μ B
  have ha := measure_inter_add_sdiff A hb (μ := singularRadialMeasure μ)
  have hbb := measure_inter_add_sdiff B hA (μ := singularRadialMeasure μ)
  rw [← ha,← hbb,inter_comm A B]
  exact add_le_add le_rfl (hout.trans hin)
end P21481
