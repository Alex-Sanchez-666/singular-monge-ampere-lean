import P21481.PlaneKernelMass
open MeasureTheory Set Filter Topology
namespace P21481
noncomputable section

theorem planeK_tail {a R : ℝ} (ha : 0 < a) (hR : 0 < R) :
    (∫ p in {p : ℝ | R < |p|}, planeK a p) ≤ a / R^2 := by
  let F := fun x : ℝ => x / (2 * Real.sqrt (x^2+a))
  have hz : Tendsto (fun x : ℝ => a/x/x) atTop (𝓝 0) :=
    (tendsto_const_nhds.div_atTop tendsto_id).div_atTop tendsto_id
  have ht : Tendsto F atTop (𝓝 (1/2)) := by
    have h := (tendsto_const_nhds (x:=(1:ℝ))).div
      (((tendsto_const_nhds (x:=(1:ℝ))).add hz).sqrt.const_mul 2) (by norm_num)
    rw [add_zero,Real.sqrt_one,mul_one] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
    simp only [Pi.div_apply,F]
    rw [show x^2+a = x^2*(1+a/x/x) by field_simp,
      Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hx.le]
    field_simp
  have hm := integral_Ioi_of_hasDerivAt_of_nonneg' (a:=R) (g':=planeK a)
    (fun x _ => planeK_primitive ha x) (fun x _ => (planeK_pos ha x).le) ht
  have h := integral_comp_abs (f:=(Ioi R).indicator (planeK a))
  have he : (fun x : ℝ => (Ioi R).indicator (planeK a) |x|) =
      {p : ℝ | R < |p|}.indicator (planeK a) := by
    funext x
    simp [indicator,planeK]
  have hme : MeasurableSet {p : ℝ | R < |p|} := (isOpen_lt continuous_const continuous_id'.abs).measurableSet
  rw [he,integral_indicator hme,
    setIntegral_indicator measurableSet_Ioi,inter_eq_self_of_subset_right (Ioi_subset_Ioi hR.le),hm] at h
  rw [h]
  let r := Real.sqrt (R^2+a)
  have hr : 0 < r := by unfold r; positivity
  have hs : r^2 = R^2+a := Real.sq_sqrt (by positivity)
  have hle : R ≤ r := by nlinarith
  change 2*(1/2-R/(2*r)) ≤ _
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right (show R^2 ≤ r*(r+R) by nlinarith) (sub_nonneg.mpr hle),
    congrArg (fun x : ℝ => r*x) hs]

end
end P21481
