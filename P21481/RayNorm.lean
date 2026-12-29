import P21481.RayCoefficients
import P21481.RayScalars
open Set Metric
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {e y : E}

noncomputable def rayU (e y : E) := ⟪e,y⟫^2 / ‖y‖^2
noncomputable def rayL (e : E) (a : ℕ) (y : E) := rayH e a y / ⟪e,y⟫

theorem rayU_bounds (he : ‖e‖ = 1) (hb : 0 < ⟪e,y⟫) :
    0 < rayU e y ∧ rayU e y ≤ 1 := by
  have hy := ray_ne_zero hb
  unfold rayU
  refine ⟨by positivity, (div_le_one (by positivity)).mpr ?_⟩
  have h := real_inner_le_norm e y
  rw [he,one_mul] at h
  exact pow_le_pow_left₀ hb.le h 2

theorem rayF_sq (a : ℕ) (he : ‖e‖ = 1) (hb : 0 < ⟪e,y⟫) :
    ‖rayF e a y‖^2 = (rayL e a y)^2 * ((a:ℝ)^2+8*((a:ℝ)+2)*rayU e y) := by
  have hy := ray_ne_zero hb
  rw [← real_inner_self_eq_norm_sq,rayF,inner_add_left,real_inner_smul_left,
    real_inner_smul_left,inner_add_right,inner_add_right]
  simp only [real_inner_smul_right,real_inner_self_eq_norm_sq,he,one_pow,
    real_inner_comm e y,rayC_eq a hb,rayD_eq]
  exact ray_norm_scalar a (‖y‖^2) ⟪e,y⟫ (rayH e a y) (by positivity) hb
end P21481
