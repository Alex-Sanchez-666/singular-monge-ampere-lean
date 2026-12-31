import P21481.LargeHeightBall
import P21481.TwoVolumeBounds
import P21481.HeightLimit
import P21481.GapMassBound
import P21481.NormalizedFunctionalLimit
import P21481.VolumeFactor
open TopologicalSpace MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]



omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem radius_large {B : ℝ → NonemptyCompacts E} {C γ : ℝ}
    (hC : 0 < C) (hg : γ < 1)
    (hb : ∀ v : ℝ, 1 ≤ v → (B v : Set E) ⊆ closedBall 0 (C * v ^ γ))
    (M : ℝ) :
    ∃ v : ℝ, 1 ≤ v ∧ ∀ θ : E, ‖θ‖ = 1 →
      v ≤ bodyGain (B v) θ 0 * (supportRadius B v θ).toReal →
      M < (supportRadius B v θ).toReal := by
  obtain ⟨v,hv,hh⟩ := ((eventually_ge_atTop (1:ℝ)).and
    ((tendsto_rpow_atTop (sub_pos.mpr hg)) (eventually_gt_atTop (C*M)))).exists
  refine ⟨v,hv,?_⟩
  intro θ hθ ht
  obtain ⟨x,hx,he⟩ := (bodyGain_greatest (B v) θ 0).1
  have hu : bodyGain (B v) θ 0 ≤ C * v ^ γ := by
    change ⟪x,θ⟫ - 0 = _ at he
    rw [← he,sub_zero]
    exact (real_inner_le_norm x θ).trans (by simpa [hθ] using mem_closedBall_zero_iff.mp (hb v hv hx))
  have hp := zero_lt_one.trans_le hv
  change C*M < v ^ (1-γ) at hh
  rw [Real.rpow_sub hp,Real.rpow_one,lt_div_iff₀ (Real.rpow_pos_of_pos hp γ)] at hh
  by_contra! hn
  have hl := ht.trans (mul_le_mul_of_nonneg_right hu ENNReal.toReal_nonneg)
  linarith [mul_le_mul_of_nonneg_left hn (show 0 ≤ C * v ^ γ by positivity)]

end P21481
