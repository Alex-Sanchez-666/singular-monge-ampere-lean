import Mathlib.MeasureTheory.Measure.Haar.Unique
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

open MeasureTheory.Measure
theorem line_haar_factor (ν : Measure E) [ν.IsAddHaarMeasure]
    (hd : Module.finrank ℝ E = 1) {e : E} (he : e ≠ 0) :
    ∃ c : ℝ≥0∞, 0 < c ∧ c ≠ ∞ ∧
      (volume : Measure ℝ).map (fun t : ℝ => t • e) = c • ν := by
  let L : ℝ →ₗ[ℝ] E := (LinearMap.id : ℝ →ₗ[ℝ] ℝ).smulRight e
  have hi : Function.Injective L := by
    intro a b hab
    exact smul_left_injective ℝ he hab
  have hs : Function.Surjective L := (finrank_eq_one_iff_of_nonzero' e he).mp hd
  let U := (LinearEquiv.ofBijective L ⟨hi,hs⟩).toContinuousLinearEquiv
  have : IsAddHaarMeasure ((volume : Measure ℝ).map U) := U.isAddHaarMeasure_map _
  let c : ℝ≥0∞ := addHaarScalarFactor ((volume : Measure ℝ).map U) ν
  have hp : 0 < c := ENNReal.coe_pos.mpr (addHaarScalarFactor_pos_of_isAddHaarMeasure _ _)
  exact ⟨c,hp,ENNReal.coe_ne_top,isAddLeftInvariant_eq_smul ((volume : Measure ℝ).map U) ν⟩

end P21481
