import P21481.PlaneSplitHeight
namespace P21481

theorem plane_high_scale {c P y : ℝ} (_hc : 0 < c) (hp : 1 ≤ P)
    (hy : planeSplitHeight P ≤ y) :
    1 ≤ y ∧ max P (Real.sqrt (4*c*y)) ≤ (1+Real.sqrt (4*c))*y^((2:ℝ)/3) := by
  have h1 : 1 ≤ Real.sqrt P := by simpa using Real.sqrt_le_sqrt hp
  have h2 : 1 ≤ y := (one_le_mul_of_one_le_of_one_le hp h1).trans hy
  have h3 := zero_lt_one.trans_le h2
  have hp' := zero_lt_one.trans_le hp
  refine ⟨h2,max_le ?_ ?_⟩
  · apply le_trans _ (le_mul_of_one_le_left (by positivity)
      (show 1 ≤ 1+Real.sqrt (4*c) from le_add_of_nonneg_right (by positivity)))
    apply le_of_pow_le_pow_left₀ (by decide : 3 ≠ 0) (by positivity)
    rw [← Real.rpow_mul_natCast h3.le,show (2:ℝ)/3*(3:ℕ) = 2 by norm_num,Real.rpow_two]
    have he : planeSplitHeight P ^ 2 = P^3 := by
      unfold planeSplitHeight
      rw [mul_pow,Real.sq_sqrt hp'.le]
      ring
    rw [← he]
    exact pow_le_pow_left₀ (mul_nonneg hp'.le (zero_le_one.trans h1)) hy 2
  rw [Real.sqrt_mul (by positivity : 0 ≤ 4*c),Real.sqrt_eq_rpow y]
  exact mul_le_mul (le_add_of_nonneg_left zero_le_one)
    (Real.rpow_le_rpow_of_exponent_le h2 (by norm_num)) (by positivity) (by positivity)
end P21481
