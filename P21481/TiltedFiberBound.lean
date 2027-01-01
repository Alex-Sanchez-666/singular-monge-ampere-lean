import P21481.ShortCoreRate
import P21481.TransverseAxis
open MeasureTheory Set Metric Filter Topology
open scoped ENNReal Pointwise RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

theorem tilted_fiber_bound (V W : Submodule ℝ E) (y : E) {M : ℝ}
    (hm : ‖y - W.starProjection y‖ ≤ M)
    (hd : dist W.starProjection V.starProjection ≤ 1/(2*(1+‖V.starProjection y‖))) :
    ‖y - V.starProjection y‖ ≤ 2*M+1 := by
  let a := ‖V.starProjection y‖
  have ha : 0 ≤ a := norm_nonneg _
  have he : 0 < 2*(1+a) := by positivity
  have h := (W.starProjection - V.starProjection).le_opNorm y
  change ‖W.starProjection y - V.starProjection y‖ ≤ _ at h
  rw [dist_eq_norm] at hd
  have hl := h.trans (mul_le_mul_of_nonneg_right hd (norm_nonneg _))
  have ht := norm_sub_le (y - W.starProjection y) (V.starProjection y - W.starProjection y)
  rw [sub_sub_sub_cancel_right,norm_sub_rev (V.starProjection y)] at ht
  have hu := norm_add_le (y - V.starProjection y) (V.starProjection y)
  rw [sub_add_cancel] at hu
  have hq : 1/(2*(1+a))*‖y‖ ≤ (‖y - V.starProjection y‖+1)/2 := by
    rw [div_mul_eq_mul_div,div_le_div_iff₀ he (by norm_num : (0:ℝ)<2)]
    change ‖y‖ ≤ ‖y - V.starProjection y‖ + a at hu
    linarith [mul_nonneg ha (norm_nonneg (y - V.starProjection y))]
  linarith [hl.trans hq]

end P21481
