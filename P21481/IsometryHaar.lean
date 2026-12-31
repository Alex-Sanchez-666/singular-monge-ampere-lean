import P21481.VolumeFactor
import P21481.Radial
open MeasureTheory Metric Set Filter Topology
open scoped RealInnerProductSpace ENNReal
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Nontrivial E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [μ.IsAddHaarMeasure]


omit [Nontrivial E] in
theorem isometry_haar_map (R : E ≃ₗᵢ[ℝ] E) : μ.map R = μ := by
  let c := ENNReal.ofReal |(LinearMap.det R.toLinearEquiv.toLinearMap)⁻¹|
  have he : μ.map R = c • μ :=
    μ.map_linearMap_addHaar_eq_smul_addHaar (f:=R.toLinearEquiv.toLinearMap)
      (LinearEquiv.isUnit_det' R.toLinearEquiv).ne_zero
  let B := ball (0:E) 1
  have hB : R ⁻¹' B = B := by ext x; simp [B]
  have h : μ B = c * μ B := by
    have h' := congrArg (fun ν : Measure E => ν B) he
    simpa only [Measure.map_apply R.continuous.measurable (show MeasurableSet B from measurableSet_ball),
      hB,Measure.smul_apply,smul_eq_mul] using h'
  have hc : c = 1 := by
    have h' := congrArg (fun x => x * (μ B)⁻¹) h
    simpa only [mul_assoc,ENNReal.mul_inv_cancel (show μ B ≠ 0 from
      (measure_ball_pos μ _ one_pos).ne') measure_ball_ne_top,mul_one] using h'.symm
  rw [he,hc,one_smul]
end P21481
