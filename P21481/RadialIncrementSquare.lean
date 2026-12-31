import P21481.RadialAnnulusQuadratic
open MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem radial_increment_square {x : E} (hx : 1/2 ≤ ‖x‖) (y : E) :
    |(‖y‖-‖x‖)^2 - ⟪‖x‖⁻¹ • x,y-x⟫^2| ≤ 2*dist y x * (dist y x)^2 := by
  have hp : 0 < ‖x‖ := by linarith
  let θ := ‖x‖⁻¹ • x
  have hθ : ‖θ‖ = 1 := by
    unfold θ
    rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ hp.ne']
  have hh := abs_real_inner_le_norm θ (y-x)
  rw [hθ,one_mul,← dist_eq_norm] at hh
  have hn : |‖y‖-‖x‖| ≤ dist y x := by rw [dist_eq_norm]; exact abs_norm_sub_norm_le _ _
  have hi : ‖x‖*⟪θ,y-x⟫ = ⟪x,y⟫-‖x‖^2 := by
    unfold θ
    rw [real_inner_smul_left,mul_inv_cancel_left₀ hp.ne',inner_sub_right,real_inner_self_eq_norm_sq]
  have he : 2*‖x‖*(‖y‖-‖x‖-⟪θ,y-x⟫) = dist y x ^ 2 - (‖y‖-‖x‖)^2 := by
    rw [radial_distance_split]
    linarith
  have hl : 0 ≤ ‖y‖-‖x‖-⟪θ,y-x⟫ := by
    apply nonneg_of_mul_nonneg_right _ (by positivity : 0 < 2*‖x‖)
    rw [he]
    have h := pow_le_pow_left₀ (abs_nonneg _) hn 2
    rw [sq_abs] at h
    exact sub_nonneg.mpr h
  have hu : |‖y‖-‖x‖-⟪θ,y-x⟫| ≤ dist y x ^ 2 := by
    rw [abs_of_nonneg hl]
    linarith [mul_le_mul_of_nonneg_right hx hl,sq_nonneg (‖y‖-‖x‖)]
  rw [sq_sub_sq,abs_mul]
  exact mul_le_mul ((abs_add_le _ _).trans (by linarith only [hn,hh])) hu (abs_nonneg _) (by positivity)

end P21481
