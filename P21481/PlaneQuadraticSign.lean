import P21481.TwoUpdates
import Mathlib.Tactic.Linarith
open scoped RealInnerProductSpace
namespace P21481

theorem plane_quadratic_sign {a b d : ℝ} (h : ∀ x y : ℝ, 0 ≤ a*x^2 + 2*b*x*y + d*y^2)
    (hn : a*d-b^2 ≠ 0) : 0 < a ∧ 0 < a*d-b^2 := by
  have ha : 0 ≤ a := by simpa using h 1 0
  have hd : 0 ≤ d := by simpa using h 0 1
  have hp : 0 < a := by
    by_contra! hle
    have hz := le_antisymm hle ha
    subst a
    have hb : b ≠ 0 := by intro hb; simp [hb] at hn
    nlinarith only [h (d+1) (-b),mul_nonneg hd (sq_nonneg b),sq_pos_of_ne_zero hb]
  refine ⟨hp,lt_of_le_of_ne ?_ (Ne.symm hn)⟩
  apply nonneg_of_mul_nonneg_right _ hp
  nlinarith only [h b (-a)]
end P21481
