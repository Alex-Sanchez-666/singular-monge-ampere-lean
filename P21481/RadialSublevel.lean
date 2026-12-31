import P21481.ScalarSectionRadius
import P21481.BodyGainLimit
import P21481.JointLocalLimit
open TopologicalSpace MeasureTheory Metric Set Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

omit [InnerProductSpace ℝ E] in
theorem radial_sublevel (n : ℕ) {ω v : ℝ} (hω : 0 < ω) (hv : 0 < v) :
    {y : E | ω * ballInverse n y ≤ v} =
      closedBall 0 ((((n:ℝ)+2)/ω) ^ ((n:ℝ)+2)⁻¹ * v ^ ((n:ℝ)+2)⁻¹) := by
  ext y
  rw [mem_ofPred_eq,mem_closedBall_zero_iff,← Real.mul_rpow (by positivity) hv.le]
  rw [show (n:ℝ)+2 = ↑(n+2:ℕ) by simp,
    ← pow_le_pow_iff_left₀ (norm_nonneg y) (by positivity) (Nat.succ_ne_zero (n+1)),
    Real.rpow_inv_natCast_pow (by positivity) (by omega)]
  unfold ballInverse
  push_cast
  field_simp

end P21481
