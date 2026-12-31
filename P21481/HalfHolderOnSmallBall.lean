import P21481.ZeroBoundaryConvex
import P21481.GradientSlope
open MeasureTheory Set Metric
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E]

theorem half_holder_on_small_ball {D : Set E} (hs : D ⊆ ball (0:E) (3/2))
    {f : E → ℝ} {M : ℝ} (hm : 0 < M)
    (hl : ∀ z ∈ D, ∀ w ∈ D, |f z - f w| ≤ M * ‖z-w‖) :
    ∀ z ∈ D, ∀ w ∈ D, |f z - f w| ≤ (M*2) * Real.sqrt ‖z-w‖ := by
  intro z hz w hw
  have h : ‖z-w‖ ≤ 4 := by
    linarith [norm_sub_le z w,mem_ball_zero_iff.mp (hs hz),mem_ball_zero_iff.mp (hs hw)]
  have h' : Real.sqrt ‖z-w‖ ≤ 2 := by
    exact (Real.sqrt_le_iff.mpr ⟨by norm_num,by linarith⟩)
  rw [mul_assoc]
  apply (hl z hz w hw).trans
  apply mul_le_mul_of_nonneg_left _ hm.le
  nlinarith [Real.sq_sqrt (norm_nonneg (z-w)),Real.sqrt_nonneg ‖z-w‖]

end P21481
