import P21481.RayJacobian
import P21481.RayNorm
import P21481.TwoUpdates
open Set Metric
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {e y : E}

variable [FiniteDimensional ℝ E]

theorem rayJ_update_det (a : ℕ) (he : ‖e‖ = 1) (hb : 0 < ⟪e,y⟫) :
    (rayJ e a y).det = (rayC e a y)^Module.finrank ℝ E *
      (((a:ℝ)+3)*((a:ℝ)+4*rayU e y)*‖y‖^2/(2*((a:ℝ)+2)*⟪e,y⟫^2)) := by
  have hy := ray_ne_zero hb
  change LinearMap.det (rayC e a y • (LinearMap.id +
    (rayLog e (a+1) a y).toLinearMap.smulRight y +
    (rayRatio e a y • rayLog e (a+2) (a+1) y).toLinearMap.smulRight e)) = _
  rw [LinearMap.det_smul,det_two_updates]
  congr 1
  simp only [ContinuousLinearMap.coe_coe,rayLog,sub_apply,
    smul_apply,smul_eq_mul,innerSL_apply_apply,
    real_inner_self_eq_norm_sq,real_inner_comm e y,he,one_pow,Nat.cast_add,Nat.cast_one,
    Nat.cast_ofNat]
  exact ray_update_scalar a (‖y‖^2) ⟪e,y⟫ (by positivity) (by positivity) hb

theorem rayJ_det {a : ℕ} (hd : Module.finrank ℝ E = a+3)
    (he : ‖e‖ = 1) (hb : 0 < ⟪e,y⟫) :
    (rayJ e a y).det = (rayL e a y)^(a+2) *
      (((a:ℝ)+3)*(2*((a:ℝ)+2))^(a+2)*((a:ℝ)+4*rayU e y)) := by
  have hy := ray_ne_zero hb
  rw [rayJ_update_det a he hb,hd,pow_succ _ (a+2),rayC_eq a hb,rayL,
    mul_pow,div_pow,div_pow]
  generalize hH : rayH e a y = H
  have hh : H * ⟪e,y⟫^(a+2) = (‖y‖^2)^(a+2) * ⟪e,y⟫^2 := by
    rw [← hH,rayH,rayMono,pow_add ⟪e,y⟫ a 2,inv_pow]
    field_simp
  field_simp
  grind
end P21481
