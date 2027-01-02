import P21481.ExteriorPenalty
import P21481.GradientSlope
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
open Set MeasureTheory Metric Filter Topology
open scoped RealInnerProductSpace ENNReal
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
theorem penalty_support_explicit {x : E} (hx : 1 < ‖x‖) :
    ∀ y : E,
      exteriorPenalty x + ⟪((‖x‖-1)/‖x‖) • x,y-x⟫ + (‖x‖-1)/(2*‖x‖) * ‖y-x‖^2 ≤ exteriorPenalty y := by
  have hr : 0 < ‖x‖ := by linarith
  intro y
  rw [exteriorPenalty, max_eq_left (by linarith : 0 ≤ ‖x‖-1),
    real_inner_smul_left,inner_sub_right,real_inner_self_eq_norm_sq,
    norm_sub_sq_real,real_inner_comm y x]
  rcases le_total 1 ‖y‖ with hy | hy
  · rw [exteriorPenalty,max_eq_left (sub_nonneg.mpr hy)]
    field_simp
    nlinarith only [sq_nonneg (‖x‖-‖y‖)]
  · rw [(penalty_zero y).mpr hy]
    have hh : ‖y‖^2 ≤ 1 := by nlinarith [norm_nonneg y]
    field_simp
    nlinarith only [mul_nonneg (sub_nonneg.mpr hx.le) (sub_nonneg.mpr (hh.trans hx.le))]

theorem exterior_hessian {x : E} (hx : 1 < ‖x‖) :
    ∀ h : E, h ≠ 0 → 0 < ⟪h,fderiv ℝ (gradient exteriorPenalty) x h⟫ := by
  have hr : 0 < ‖x‖ := by linarith
  have hn := (Real.hasDerivAt_sqrt (show ‖x‖^2 ≠ 0 by positivity)).comp_hasFDerivAt x
    (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  have hd : HasFDerivAt (fun z : E => ‖z‖) (‖x‖⁻¹ • innerSL ℝ x) x := by
    have hn' := hn.congr_of_eventuallyEq (show (fun z : E => ‖z‖) =ᶠ[𝓝 x]
      (Real.sqrt ∘ fun z : E => ‖z‖^2) from Eventually.of_forall fun z =>
        (Real.sqrt_sq (norm_nonneg z)).symm)
    apply hn'.congr_fderiv
    ext1 h
    simp [two_smul,Real.sqrt_sq (norm_nonneg x)]
    field_simp
    ring
  have hi := (hasDerivAt_inv hr.ne').comp_hasFDerivAt x hd
  have heq : gradient exteriorPenalty =ᶠ[𝓝 x] (fun z : E => z - ‖z‖⁻¹ • z) := by
    filter_upwards [continuous_norm.continuousAt (x:=x) |>.eventually (lt_mem_nhds hx)] with z hz
    have hz' : 0 < ‖z‖ := lt_trans zero_lt_one hz
    have hd' : DifferentiableAt ℝ exteriorPenalty z := by
      apply ((((differentiableAt_id.norm ℝ (norm_ne_zero_iff.mp hz'.ne')).sub_const
        (1:ℝ)).pow 2).mul_const (2:ℝ)⁻¹).congr_of_eventuallyEq
      filter_upwards [continuous_norm.continuousAt (x:=z) |>.eventually (lt_mem_nhds hz)] with w hw
      change exteriorPenalty w = (‖w‖ - 1)^2 * (2:ℝ)⁻¹
      rw [exteriorPenalty,max_eq_left (sub_nonneg.mpr hw.le),div_eq_mul_inv]
    apply gradient_eq_slope isOpen_univ (mem_univ _) hd'
    intro y _
    have H := penalty_support_explicit hz y
    rw [show z - ‖z‖⁻¹ • z = ((‖z‖-1)/‖z‖) • z by
      rw [sub_div,div_self hz'.ne',one_div,sub_smul,one_smul]]
    exact (le_add_of_nonneg_right (by positivity)).trans H
  erw [heq.fderiv_eq,((hasFDerivAt_id x).sub (hi.smul (hasFDerivAt_id x))).fderiv]
  intro h hh
  simp [inner_sub_right,inner_add_right,real_inner_smul_right,
    real_inner_comm x h]
  field_simp
  nlinarith [mul_pos (sub_pos.mpr hx) (show 0 < ‖x‖^2 * ‖h‖^2 by positivity),sq_nonneg ⟪h,x⟫]
end P21481
