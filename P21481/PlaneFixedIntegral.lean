import P21481.PlaneAxisMeasurable
import P21481.PlaneFixedPoint
import P21481.PlaneQuarterTail
import P21481.PlaneMomentMeasurable
import P21481.PlaneCrossHeight
open MeasureTheory Set Filter
namespace P21481

theorem plane_fixed_integral {q : ℝ → ℝ} (hm : Monotone q) (hq : Continuous q)
    (hp : PlaneRayGrowth q) (hn : PlaneRayGrowth (fun x => -q (-x))) :
    ∃ K > (0:ℝ), ∀ᶠ P in atTop, ∀ c : ℝ, 0 < c →
      let b := planeCrossHeight c P
      let f := fun y => (planeSmoothedMoment c 1 y q - planeA q (Real.sqrt (4*c*y)))/y
      IntegrableOn f (Ioi b) ∧ (∫ y in Ioi b, |f y|) ≤ K*planeA q P := by
  obtain ⟨D,hD,h⟩ := plane_fixed_point hm hq hp hn
  refine ⟨4*D,by positivity,?_⟩
  filter_upwards [h,eventually_gt_atTop 0] with P hP hpos
  intro c hc b f
  have hb : 0 < b := plane_cross_pos hc hpos
  have hu : Ioi b ⊆ Ioi 0 := Ioi_subset_Ioi hb.le
  have hf : AEStronglyMeasurable f (volume.restrict (Ioi b)) := by
    unfold f
    simp_rw [div_eq_mul_inv]
    have hs : Continuous (fun y : ℝ => Real.sqrt (4*c*y)) := by fun_prop
    exact ((plane_moment_measurable hc one_pos hq measurableSet_Ioi hu).sub
      (plane_axis_measurable hq hs measurableSet_Ioi (fun y hy => by
        have : 0 < y := hu hy
        positivity))).mul (show Measurable (fun y : ℝ => y⁻¹) by fun_prop).aestronglyMeasurable
  obtain ⟨hi,he⟩ := plane_quarter_tail hb (D*planeA q P)
  have hl : ∀ᵐ y ∂volume.restrict (Ioi b),
      ‖f y‖ ≤ D*planeA q P*b^((1:ℝ)/4)*y^(-(5:ℝ)/4) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    have hy' := hb.trans hy
    have ht := hP.2 c y hc (le_of_lt hy)
    unfold f
    rw [Real.norm_eq_abs,abs_div,abs_of_pos hy']
    exact (div_le_div_of_nonneg_right ht hy'.le).trans_eq (by
      rw [mul_div_assoc,plane_quarter_identity hb hy']; ring)
  have hfi := hi.mono' hf hl
  refine ⟨hfi,?_⟩
  simp_rw [← Real.norm_eq_abs]
  exact (integral_mono_ae hfi.norm hi hl).trans_eq (he.trans (by ring))
end P21481
