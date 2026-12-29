import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Basic.Real.Basic
namespace P21481

theorem radial_scalar_bounds {l a X s t : ℝ} (ha : 1 ≤ a) (hl : a+2 ≤ l)
    (hs : s^2 ≤ X) :
    let w := 2*l*s-a*t
    let K := 2*l + 8*l^2 + 2*(a+1)^2 + a
    let J := X+t^2
    let Q := w^2+2*l*(X-2*s^2)+a*t^2
    1/l*J ≤ Q ∧ Q ≤ K*J ∧ (w-t)^2 ≤ K*J := by
  intro w K J Q
  have ha' : 0 < a := by linarith
  have hl' : 1 ≤ l := by linarith
  have hl0 : 0 < l := by linarith
  have hx := (sq_nonneg s).trans hs
  have hw : 4*l^2*s^2 ≤ (a+1)*(w^2+a*t^2) := by
    have hh := mul_nonneg ha'.le (sq_nonneg (w-t))
    unfold w at hh ⊢
    linarith
  have hw' : (a+1)*(w^2+a*t^2) ≤ (l-1)*(w^2+a*t^2) :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hu : w^2 ≤ 8*l^2*X + 2*a^2*t^2 := by
    unfold w
    linarith [sq_nonneg (2*l*s+a*t),mul_le_mul_of_nonneg_left hs (sq_nonneg l)]
  have hv : (w-t)^2 ≤ 8*l^2*X + 2*(a+1)^2*t^2 := by
    unfold w
    linarith [sq_nonneg (2*l*s+(a+1)*t),mul_le_mul_of_nonneg_left hs (sq_nonneg l)]
  have ht : 2*a^2*t^2 ≤ 2*(a+1)^2*t^2 :=
    mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
  refine ⟨?_,?_,?_⟩
  · rw [div_mul_eq_mul_div,one_mul,div_le_iff₀ hl0]
    unfold J Q
    linarith [hw.trans hw',mul_le_mul_of_nonneg_right (show 1 ≤ l^2 by nlinarith) hx,
      mul_le_mul_of_nonneg_right ha (sq_nonneg t),sq_nonneg w]
  · unfold K J Q
    linarith [show 0 ≤ l*s^2 by positivity,show 0 ≤ l*t^2 by positivity,
      show 0 ≤ l^2*t^2 by positivity,show 0 ≤ (a+1)^2*X by positivity,show 0 ≤ a*X by positivity]
  unfold K J
  linarith [show 0 ≤ l*X by positivity,show 0 ≤ l*t^2 by positivity,
    show 0 ≤ l^2*t^2 by positivity,show 0 ≤ (a+1)^2*X by positivity,
    show 0 ≤ a*X by positivity,show 0 ≤ a*t^2 by positivity]
end P21481
