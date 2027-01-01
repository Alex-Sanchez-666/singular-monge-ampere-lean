import P21481.PlaneMomentGrowth
namespace P21481

theorem plane_high_cost {L K B y : ℝ} (hl : 0 < L) (hk : 0 < K) (hb : 0 < B) (hy : 0 < y)
    (hu : L ≤ B*y^((2:ℝ)/3)) :
    19488*(K^((3:ℝ)/2)*L^((27:ℝ)/16)/y^((3:ℝ)/2))/L ≤
      (19488*K^((3:ℝ)/2)*B^((11:ℝ)/16))*y^(-(25:ℝ)/24) := by
  calc
    _ = 19488*K^((3:ℝ)/2)*L^((11:ℝ)/16)/y^((3:ℝ)/2) := by
      rw [show (27:ℝ)/16 = 11/16+1 by norm_num,Real.rpow_add hl,Real.rpow_one]
      field_simp
    _ ≤ 19488*K^((3:ℝ)/2)*(B*y^((2:ℝ)/3))^((11:ℝ)/16)/y^((3:ℝ)/2) := by gcongr
    _ = _ := by
      rw [Real.mul_rpow hb.le (by positivity),← Real.rpow_mul hy.le,
        show -(25:ℝ)/24 = 2/3*(11/16)-3/2 by norm_num,Real.rpow_sub hy]
      ring
end P21481
