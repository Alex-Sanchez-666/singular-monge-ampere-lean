import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
namespace P21481

theorem ray_positive_height {a h q : ℝ} (ha : 0 < a) (hq : 0 ≤ q)
    (hp : 0 < h ∨ 0 < q) :
    ∃ b : ℝ, 0 < b ∧ 2*(a+2)*b*(b-h) = a*(q+b^2) := by
  let v := (a+2)*h
  let D := v^2 + a*(a+4)*q
  have hd : 0 ≤ D := by unfold D; positivity
  have hl : 0 < v + Real.sqrt D := by
    rcases hp with hpos|hpos
    · unfold v
      positivity
    have hh : v^2 < (Real.sqrt D)^2 := by
      rw [Real.sq_sqrt hd]
      exact lt_add_of_pos_right _ (by positivity)
    nlinarith [Real.sqrt_nonneg D]
  refine ⟨(v + Real.sqrt D)/(a+4), by positivity, ?_⟩
  have hh := Real.sq_sqrt hd
  have hv : v = (a+2)*h := rfl
  field_simp
  unfold D at hh
  rw [hv] at hh
  unfold D; rw [hv]
  linarith only [congrArg (fun u => (a+4)*u) hh]
end P21481
