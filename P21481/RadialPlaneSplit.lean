import P21481.ModelRadial
import P21481.RemovePlane
open Metric
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem radial_plane_split (f : ℝ → ℝ) (x y : E) (m : ℝ) :
    removePlane (fun z => f ‖z‖) (m • x) (f ‖x‖ - m*‖x‖^2) y =
      (f ‖y‖ - f ‖x‖ - m*‖x‖*(‖y‖-‖x‖)) +
      m*(‖x‖*‖y‖ - ⟪x,y⟫) := by
  rw [removePlane,real_inner_smul_left]
  ring

theorem radial_distance_split (x y : E) :
    dist y x ^ 2 = (‖y‖-‖x‖)^2 + 2*(‖x‖*‖y‖ - ⟪x,y⟫) := by
  rw [dist_comm,dist_eq_norm,norm_sub_sq_real]
  ring

theorem radial_plane_bounds (f : ℝ → ℝ) (x y : E) {m a b : ℝ}
    (hl : 2*a ≤ m) (hu : m ≤ 2*b)
    (hr : a*(‖y‖-‖x‖)^2 ≤ f ‖y‖ - f ‖x‖ - m*‖x‖*(‖y‖-‖x‖) ∧
      f ‖y‖ - f ‖x‖ - m*‖x‖*(‖y‖-‖x‖) ≤ b*(‖y‖-‖x‖)^2) :
    a*dist y x ^ 2 ≤ removePlane (fun z => f ‖z‖) (m • x) (f ‖x‖ - m*‖x‖^2) y ∧
    removePlane (fun z => f ‖z‖) (m • x) (f ‖x‖ - m*‖x‖^2) y ≤ b*dist y x ^ 2 := by
  rw [radial_plane_split,radial_distance_split]
  have h := sub_nonneg.mpr (real_inner_le_norm x y)
  constructor <;> linarith [hr.1,hr.2,mul_le_mul_of_nonneg_right hl h,mul_le_mul_of_nonneg_right hu h]

end P21481
