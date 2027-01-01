import P21481.PlaneGreenOfEquation
import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Arsinh
open MeasureTheory Set Filter Topology
namespace P21481
noncomputable section

theorem plane_envelope_slope {f g : ℝ → ℝ} {x : ℝ} (hc : ContinuousAt g x)
    (h : ∀ t, g x * (t-x) ≤ f t - f x ∧ f t - f x ≤ g t * (t-x)) :
    HasDerivAt f (g x) x := by
  rw [hasDerivAt_iff_tendsto_slope_left_right]
  constructor
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (hc.continuousWithinAt (s:=Iio x)).tendsto tendsto_const_nhds ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with t ht
      rw [slope_def_field,le_div_iff_of_neg (sub_neg.mpr ht)]
      exact (h t).2
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [slope_def_field,div_le_iff_of_neg (sub_neg.mpr ht)]
    exact (h t).1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (hc.continuousWithinAt (s:=Ioi x)).tendsto ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with t ht
    rw [slope_def_field,le_div_iff₀ (sub_pos.mpr ht)]
    exact (h t).1
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [slope_def_field,div_le_iff₀ (sub_pos.mpr ht)]
  exact (h t).2

end
end P21481
