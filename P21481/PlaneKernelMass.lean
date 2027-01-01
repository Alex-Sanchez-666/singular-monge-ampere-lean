import P21481.PlaneKernel
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
open MeasureTheory Set Filter Topology
namespace P21481
noncomputable section

theorem planeK_mass {a : ℝ} (ha : 0 < a) : (∫ p, planeK a p) = 1 := by
  have hz : Tendsto (fun x : ℝ => a/x/x) atTop (𝓝 0) :=
    (tendsto_const_nhds.div_atTop tendsto_id).div_atTop tendsto_id
  have ht : Tendsto (fun x : ℝ => x / (2 * Real.sqrt (x^2+a))) atTop (𝓝 (1/2)) := by
    have h := (tendsto_const_nhds (x:=(1:ℝ))).div
      (((tendsto_const_nhds (x:=(1:ℝ))).add hz).sqrt.const_mul 2) (by norm_num)
    rw [add_zero,Real.sqrt_one,mul_one] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
    simp only [Pi.div_apply]
    rw [show x^2+a = x^2*(1+a/x/x) by field_simp,
      Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hx.le]
    field_simp
  have hm := integral_Ioi_of_hasDerivAt_of_nonneg' (a:=0) (g':=planeK a)
    (fun x _ => planeK_primitive ha x) (fun x _ => (planeK_pos ha x).le) ht
  have h := integral_comp_abs (f:=planeK a)
  simp only [planeK,sq_abs] at h
  unfold planeK at hm ⊢
  rw [h,hm]
  norm_num

theorem planeK_integrable {a : ℝ} (ha : 0 < a) : Integrable (planeK a) := by
  by_contra h
  have he := planeK_mass ha
  rw [integral_undef h] at he
  exact zero_ne_one he

end
end P21481
