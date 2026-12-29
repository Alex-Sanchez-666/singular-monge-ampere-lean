import P21481.RayPotential
import P21481.QuotientTangent
open Set Metric
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {e y : E}

theorem rayMono_strict {m n : ℕ} (hm : n < m) (hy : 0 < ⟪e,y⟫)
    {z : E} (hz : z = 0 ∨ 0 < ⟪e,z⟫) (hne : z ≠ y) :
    rayMono e m n y + (rayMono e m n y • rayLog e m n y) (z-y) < rayMono e m n z := by
  have yp := ray_ne_zero hy
  have mp : 0 < m := by omega
  have hpos := rayMono_pos hy m n
  rw [smul_apply,smul_eq_mul]
  rw [← show rayMono e m n y * (1+rayLog e m n y (z-y)) =
      rayMono e m n y + rayMono e m n y * rayLog e m n y (z-y) by ring]
  rcases hz with rfl|hz
  · have heq : rayLog e m n y (0-y) = -(2*(m:ℝ)) + n := by
      simp [rayLog]
      field_simp
    rw [heq,show rayMono e m n (0:E) = 0 by simp [rayMono,mp.ne']]
    have hn : (n:ℝ) < m := by exact_mod_cast hm
    have hp : (1:ℝ) ≤ m := by exact_mod_cast mp
    exact mul_neg_of_pos_of_neg hpos (by linarith)
  have zp := ray_ne_zero hz
  have hs := quotient_tangent hm
    (by positivity : 0 < ‖z‖^2/‖y‖^2) (div_pos hz hy)
  have hlog : rayLog e m n y (z-y) <
      (m:ℝ)*(‖z‖^2/‖y‖^2-1) - (n:ℝ)*(⟪e,z⟫/⟪e,y⟫-1) := by
    have hd : 0 < ‖z-y‖^2 := by exact sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne))
    rw [norm_sub_sq_real,real_inner_comm y z] at hd
    simp only [rayLog,sub_apply,smul_apply,smul_eq_mul,innerSL_apply_apply,
      inner_sub_right,real_inner_self_eq_norm_sq]
    field_simp
    linarith only [mul_pos (mul_pos (by positivity : 0 < (m:ℝ)) hy) hd]
  have hlt := mul_lt_mul_of_pos_left
    (lt_of_lt_of_le (show 1 + rayLog e m n y (z-y) < 1+(m:ℝ)*(‖z‖^2/‖y‖^2-1) - (n:ℝ)*(⟪e,z⟫/⟪e,y⟫-1) by linarith only [hlog]) hs) hpos
  convert hlt using 1
  unfold rayMono
  rw [div_pow,div_pow,inv_pow,inv_pow]
  field_simp
end P21481
