import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import P21481.LimitFunctionalAC
import P21481.ConcaveRightDerivative
import P21481.LimitSupportConcave
import P21481.NormalizedFunctionalLimit
import P21481.VolumeFactor
open TopologicalSpace MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem positive_antitone_of_ae_deriv {f : ℝ → ℝ}
    (hc : ∀ a b, 0 < a → a ≤ b → AbsolutelyContinuousOnInterval f a b)
    (hd : ∀ᵐ v ∂(volume : Measure ℝ), 0 < v → deriv f v ≤ 0) :
    AntitoneOn f (Ioi 0) := by
  intro a ha b _ hab
  rw [← sub_nonpos,← (hc a b ha hab).integral_deriv_eq_sub,
    intervalIntegral.integral_of_le hab]
  apply integral_nonpos_of_ae
  filter_upwards [ae_restrict_of_ae hd,ae_restrict_mem measurableSet_Ioc] with v hv h
  exact hv (lt_trans ha h.1)

end P21481
