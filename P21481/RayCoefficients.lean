import P21481.RayPotential
open Set Metric
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {e y : E}

noncomputable def rayRatio (e : E) (a : ℕ) (y : E) : ℝ :=
  -(a:ℝ) * ‖y‖^2 / (2*((a:ℝ)+2)*⟪e,y⟫)

theorem rayC_eq (a : ℕ) (hb : 0 < ⟪e,y⟫) :
    rayC e a y = rayH e a y * (2*((a:ℝ)+2)/‖y‖^2) := by
  have hy := ray_ne_zero hb
  unfold rayC rayH rayMono
  rw [pow_succ (‖y‖^2) (a+1)]
  field_simp

theorem rayD_eq (a : ℕ) :
    rayD e a y = -(rayH e a y * ((a:ℝ)/⟪e,y⟫)) := by
  unfold rayD rayH rayMono
  rw [pow_succ (⟪e,y⟫⁻¹) a,div_eq_mul_inv]
  ring

theorem rayD_ratio (a : ℕ) (hb : 0 < ⟪e,y⟫) :
    rayD e a y = rayC e a y * rayRatio e a y := by
  have hy := ray_ne_zero hb
  rw [rayD_eq,rayC_eq a hb,rayRatio]
  field_simp
end P21481
