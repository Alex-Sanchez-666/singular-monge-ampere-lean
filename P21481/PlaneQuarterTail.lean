import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
open MeasureTheory Set
namespace P21481

theorem plane_quarter_tail {b : ℝ} (hb : 0 < b) (M : ℝ) :
    IntegrableOn (fun y => M*b^((1:ℝ)/4)*y^(-(5:ℝ)/4)) (Ioi b) ∧
    (∫ y in Ioi b, M*b^((1:ℝ)/4)*y^(-(5:ℝ)/4)) = 4*M := by
  have h : -(5:ℝ)/4 < -1 := by norm_num
  refine ⟨(integrableOn_Ioi_rpow_of_lt h hb).const_mul _,?_⟩
  rw [integral_const_mul,integral_Ioi_rpow_of_lt h hb,
    show -(5:ℝ)/4+1 = -(1/4) by norm_num,Real.rpow_neg hb.le]
  field_simp

theorem plane_quarter_identity {b y : ℝ} (hb : 0 < b) (hy : 0 < y) :
    Real.sqrt (Real.sqrt (b/y))/y = b^((1:ℝ)/4)*y^(-(5:ℝ)/4) := by
  rw [Real.sqrt_eq_rpow,Real.sqrt_eq_rpow,← Real.rpow_mul (by positivity),
    show (1:ℝ)/2*(1/2) = 1/4 by norm_num, Real.div_rpow hb.le hy.le,
    show -(5:ℝ)/4 = -(1/4+1) by norm_num, Real.rpow_neg hy.le,
    Real.rpow_add hy,Real.rpow_one]
  ring
end P21481
