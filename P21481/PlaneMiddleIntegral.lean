import P21481.PlaneHeightIntegral
import P21481.PlaneMomentMeasurable
import P21481.PlaneCrossHeight
open MeasureTheory Set Filter
namespace P21481

theorem plane_middle_integral {q : ℝ → ℝ} (hm : Monotone q) (hq : Continuous q)
    (hp : PlaneRayGrowth q) (hn : PlaneRayGrowth (fun x => -q (-x))) :
    ∃ K > (0:ℝ), ∀ᶠ P in atTop, ∀ c : ℝ, 0 < c →
      let b := planeCrossHeight c P
      let f := fun y => (planeSmoothedMoment c P y q - planeA q P)/y
      IntegrableOn f (Ioc 0 b) ∧ (∫ y in Ioc 0 b, |f y|) ≤ K*planeA q P := by
  obtain ⟨D,hD,h⟩ := plane_moment_scales hm hq hp hn
  refine ⟨2*D,by positivity,?_⟩
  filter_upwards [h,eventually_gt_atTop 0] with P hP hpos
  intro c hc b f
  have hb : 0 < b := plane_cross_pos hc hpos
  have hf : AEStronglyMeasurable f (volume.restrict (Ioc 0 b)) := by
    unfold f
    simp_rw [div_eq_mul_inv]
    exact ((plane_moment_measurable hc hpos hq measurableSet_Ioc Ioc_subset_Ioi_self).sub
      aestronglyMeasurable_const).mul (show Measurable (fun y : ℝ => y⁻¹) by fun_prop).aestronglyMeasurable
  have h0 := plane_height_integral (Real.sqrt_nonneg b) (D*planeA q P*(Real.sqrt b)⁻¹)
  rw [Real.sq_sqrt hb.le] at h0
  obtain ⟨hi,he⟩ := h0
  have hl : ∀ᵐ y ∂volume.restrict (Ioc 0 b),
      ‖f y‖ ≤ D*planeA q P*(Real.sqrt b)⁻¹/Real.sqrt y := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
    obtain ⟨hs,hr⟩ := plane_cross_lower hc hpos hy.1 hy.2
    have ht := (hP.2.2 c y hc hy.1).1 hs
    unfold f
    rw [Real.norm_eq_abs,abs_div,abs_of_pos hy.1]
    exact (div_le_div_of_nonneg_right ht hy.1.le).trans_eq (by
      rw [mul_div_assoc,hr,← mul_div_assoc])
  have hfi := hi.mono' hf hl
  refine ⟨hfi,?_⟩
  simp_rw [← Real.norm_eq_abs]
  exact (integral_mono_ae hfi.norm hi hl).trans_eq (he.trans (by field_simp))
end P21481
