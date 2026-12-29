import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.InnerProductSpace.Calculus
open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {w : E} {W : Set E} {k : E → ℝ} {a : ℕ}

/-- Angular integral in the cone potential. -/
noncomputable def angularIntegral (a : ℕ) (k : E → ℝ) (w : E) : ℝ :=
  ∫ r : ℝ in 0..1, r^(a-1)*k (r • w)

theorem angularIntegral_rescale (ha : 0 < a) (k : E → ℝ) (w : E) (t : ℝ) :
    t^a * angularIntegral a k (t • w) = ∫ r : ℝ in 0..t, r^(a-1)*k (r • w) := by
  have h := intervalIntegral.smul_integral_comp_mul_right
    (a:=(0:ℝ)) (b:=1) (fun r : ℝ => r^(a-1)*k (r • w)) t
  rw [zero_mul,one_mul,smul_eq_mul] at h
  rw [← h,show t^a = t*t^(a-1) by
    conv_lhs => rw [← Nat.succ_pred_eq_of_pos ha,pow_succ']
    rfl, mul_assoc,angularIntegral,← intervalIntegral.integral_const_mul]
  congr 1
  apply intervalIntegral.integral_congr
  intro r _
  dsimp only
  rw [mul_pow,smul_smul]
  ring
end P21481
