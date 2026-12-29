import P21481.RayCoefficients
import P21481.RayMonoDerivative
open Set Metric
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {e y : E}

noncomputable def rayJ (e : E) (a : ℕ) (y : E) : E →L[ℝ] E :=
  rayC e a y • (ContinuousLinearMap.id ℝ E +
    (rayLog e (a+1) a y).smulRight y +
    (rayRatio e a y • rayLog e (a+2) (a+1) y).smulRight e)

theorem rayH_deriv (a : ℕ) (hb : 0 < ⟪e,y⟫) :
    HasFDerivAt (rayH e a) (innerSL ℝ (rayF e a y)) y := by
  apply (rayMono_deriv hb (a+2) a).congr_fderiv
  ext1 w
  rw [innerSL_apply_apply,rayF,inner_add_left,real_inner_smul_left,
    real_inner_smul_left,rayC_eq a hb,rayD_eq]
  simp [rayLog,rayH]
  ring

theorem rayF_deriv (a : ℕ) (hb : 0 < ⟪e,y⟫) :
    HasFDerivAt (rayF e a) (rayJ e a y) y := by
  have hC := (rayMono_deriv hb (a+1) a).const_mul (2*((a:ℝ)+2))
  have hD := (rayMono_deriv hb (a+2) (a+1)).const_mul (-(a:ℝ))
  apply ((hC.smul (hasFDerivAt_id y)).add
    (hD.smul (hasFDerivAt_const e y))).congr_fderiv
  ext1 w
  simp only [smul_smul,← rayC.eq_def,← rayD.eq_def]
  rw [rayD_ratio a hb]
  simp [rayJ,smul_add,smul_smul,mul_assoc]
end P21481
