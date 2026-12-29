import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
namespace P21481

theorem ray_update_scalar (a A b : ℝ) (ha : 0 ≤ a) (hA : 0 < A) (hb : 0 < b) :
    let r := -a*A/(2*(a+2)*b)
    (1+(2*(a+1)/A*A-a/b*b))*(1+r*(2*(a+2)/A*b-(a+1)/b*1)) -
      (2*(a+1)/A*b-a/b*1)*(r*(2*(a+2)/A*A-(a+1)/b*b)) =
    (a+3)*(a+4*(b^2/A))*A/(2*(a+2)*b^2) := by
  dsimp
  have hp : 0 < a+2 := by linarith
  field_simp
  ring

theorem ray_norm_scalar (a A b H : ℝ) (hA : 0 < A) (hb : 0 < b) :
    let C := H * (2*(a+2)/A)
    let D := -(H * (a/b))
    C*(C*A+D*b)+D*(C*b+D*1) = (H/b)^2 * (a^2+8*(a+2)*(b^2/A)) := by
  dsimp
  field_simp
  ring
end P21481
