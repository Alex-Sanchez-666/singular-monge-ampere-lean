import P21481.SplitShortSections
import P21481.AxisStretch
import P21481.ShortSliceVolume
open MeasureTheory Set Metric Filter Topology
open scoped ENNReal Pointwise RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [FiniteDimensional ℝ E] {d : ℕ}

omit [FiniteDimensional ℝ E] in
theorem far_rank_of_pair {L T : E ≃ₗ[ℝ] E} {t R r a : ℝ}
    (ht : 0 < t) (hR : 0 < R) (hr : 0 < r)
    (hp : ∀ x y : E, ⟪L y,T x⟫ = t * ⟪y,x⟫)
    {z x : E} (hz : 2*r*‖L z‖ ≤ a*R) (hx : 1/2 < ⟪z,x⟫) :
    t/R*r < a*‖T x‖ := by
  have h := mul_lt_mul_of_pos_left hx ht
  rw [← hp] at h
  have h₁ := mul_lt_mul_of_pos_left (h.trans_le (real_inner_le_norm _ _))
    (show 0 < 2*r by positivity)
  have h₂ := mul_le_mul_of_nonneg_right hz (norm_nonneg (T x))
  rw [div_mul_eq_mul_div,div_lt_iff₀ hR]
  linarith

end P21481
