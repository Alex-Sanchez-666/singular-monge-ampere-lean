import P21481.ScaleMeasure
import P21481.LimitGradientLaw
import P21481.ProjectedWeightShape
import P21481.GapMassBound
import P21481.NormalizedFunctionalLimit
import P21481.VolumeFactor
open TopologicalSpace MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

open scoped InnerProductSpace

omit [BorelSpace E] in
theorem rank_one_radial (ν : Measure E) [ν.IsAddHaarMeasure] (hk : Module.finrank ℝ E = 1) :
    ∃ a : ℝ≥0∞, 0 < a ∧ a ≠ ∞ ∧ ν = a • singularRadialMeasure ν := by
  let c := ν.real (ball (0:E) 1)
  have hp : 0 < c := ENNReal.toReal_pos (measure_ball_pos ν 0 one_pos).ne' measure_ball_lt_top.ne
  refine ⟨ENNReal.ofReal c,ENNReal.ofReal_pos.mpr hp,ENNReal.ofReal_ne_top,?_⟩
  simp only [singularRadialMeasure,hk,Nat.cast_one,one_mul,sub_self,Real.rpow_zero,mul_one]
  rw [withDensity_const,smul_smul,← ENNReal.ofReal_mul hp.le]
  change ν = ENNReal.ofReal (c*c⁻¹) • ν
  rw [mul_inv_cancel₀ hp.ne',ENNReal.ofReal_one,one_smul]

end P21481
