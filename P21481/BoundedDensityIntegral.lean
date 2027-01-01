import P21481.AxisSplitting
import P21481.FiberHaar
import P21481.ProjectedBallBetween
open MeasureTheory Set Metric Filter Topology
open scoped ENNReal Pointwise RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [MeasurableSpace E]
theorem bounded_density_integral (ν : Measure E) (g : E → ℝ≥0∞)
    {S T : Set E} (hs : MeasurableSet S) (ht : MeasurableSet T)
    {a b C : ℝ≥0∞} (hb : b ≠ ∞)
    (hl : ∀ x ∈ S, a ≤ g x) (hu : ∀ x ∈ T, b*g x ≤ C)
    (hz : ∀ x ∉ T, g x = 0) :
    a*ν S ≤ (∫⁻ x, g x ∂ν) ∧ b*(∫⁻ x, g x ∂ν) ≤ C*ν T := by
  constructor
  · rw [← setLIntegral_const,← lintegral_indicator hs]
    apply lintegral_mono
    intro x
    by_cases h : x ∈ S
    · rw [indicator_of_mem h]
      exact hl x h
    rw [indicator_of_notMem h]
    exact zero_le
  rw [← setLIntegral_const,← lintegral_indicator ht,← lintegral_const_mul' _ _ hb]
  apply lintegral_mono
  intro x
  by_cases h : x ∈ T
  · rw [indicator_of_mem h]
    exact hu x h
  simp only [hz x h,le_refl,mul_zero,indicator_of_notMem h]

end P21481
