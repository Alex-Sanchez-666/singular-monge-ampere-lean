import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.InnerProductSpace.Dual
import P21481.SlopeCore

open scoped RealInnerProductSpace
namespace P21481

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A conjugate sublevel written without extended-real arithmetic. -/
def sectionAt (D : Set E) (u : E → ℝ) (t : ℝ) : Set E :=
  {y | ∀ z ∈ D, ⟪y, z⟫ - u z ≤ t}

theorem slope_mem_section {D : Set E} {u : E → ℝ} {x y : E}
    (hy : y ∈ slopes D u x) (hx : 0 ≤ u x) :
    y ∈ sectionAt D u (‖x‖ * ‖y‖) := by
  intro z hz
  have h := hy z hz
  rw [inner_sub_right] at h
  linarith [real_inner_le_norm y x]

theorem root_bound {d : ℕ} (hd : 0 < d) {a b : ℝ} (ha : 0 ≤ a)
    (h : a ^ d ≤ b) : a ≤ b ^ (1 / (d : ℝ)) := by
  have hp : (0 : ℝ) < d := by exact_mod_cast hd
  have H := Real.rpow_le_rpow (by positivity) h (show 0 ≤ 1 / (d : ℝ) by positivity)
  rwa [← Real.rpow_natCast_mul ha, mul_one_div_cancel hp.ne', Real.rpow_one] at H

/-- Dual section bound in power form implies both pointwise estimates in
the normalized local theorem, at each slope in the admissible height range. -/
theorem local_rates {D : Set E} {u : E → ℝ} {x y : E} {d : ℕ} (hd : 0 < d)
    {A T : ℝ} (hA : 0 ≤ A)
    (sections : ∀ t ∈ Set.Icc 0 T, ∀ p ∈ sectionAt D u t, ‖p‖ ^ (d+1) ≤ A * t)
    (h0 : (0:E) ∈ D) (hu : u 0 = 0) (hx : 0 ≤ u x)
    (hy : y ∈ slopes D u x) (ht : ‖x‖ * ‖y‖ ≤ T) :
    ‖y‖ ≤ A ^ (1 / (d : ℝ)) * ‖x‖ ^ (1 / (d : ℝ)) ∧
    u x ≤ A ^ (1 / (d : ℝ)) * ‖x‖ ^ (1 + 1 / (d : ℝ)) := by
  have h := sections _ ⟨by positivity, ht⟩ y (slope_mem_section hy hx)
  rw [pow_succ, ← mul_assoc] at h
  have hpow : ‖y‖ ^ d ≤ A * ‖x‖ := by
    rcases (norm_nonneg y).eq_or_lt with he|hp
    · rw [← he, zero_pow hd.ne']
      positivity
    exact le_of_mul_le_mul_right h hp
  have hs := root_bound hd (norm_nonneg y) hpow
  rw [Real.mul_rpow hA (norm_nonneg x)] at hs
  refine ⟨hs, ?_⟩
  have hzero := hy 0 h0
  rw [zero_sub, inner_neg_right, hu] at hzero
  rw [Real.rpow_add_of_nonneg (norm_nonneg x) (by norm_num) (by positivity), Real.rpow_one]
  nlinarith [real_inner_le_norm y x, mul_le_mul_of_nonneg_right hs (norm_nonneg x)]

end P21481
