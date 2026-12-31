import P21481.RotateInput
open MeasureTheory Metric Set Filter Topology
open scoped RealInnerProductSpace ENNReal
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Nontrivial E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [μ.IsAddHaarMeasure]


omit [Nontrivial E] in
theorem projected_neg_map (D : E ≃ₗ[ℝ] E) :
    ((singularRadialMeasure μ).map D).map (fun x => -x) = (singularRadialMeasure μ).map D := by
  have hm : Measurable D := D.toContinuousLinearEquiv.continuous.measurable
  rw [Measure.map_map measurable_neg hm]
  have he : (fun x => -x) ∘ D = ⇑((LinearIsometryEquiv.neg ℝ (E:=E)).toLinearEquiv.trans D) := by
    funext x
    change -D x = D (-x)
    rw [map_neg]
  rw [he,radial_rotate_input]

omit [Nontrivial E] in
theorem projected_even_test (D : E ≃ₗ[ℝ] E) (f : E → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ x, f x + f (-x) ∂(singularRadialMeasure μ).map D) =
      2 * ∫⁻ x, f x ∂(singularRadialMeasure μ).map D := by
  have h := lintegral_map (μ:=(singularRadialMeasure μ).map D) hf measurable_neg
  rw [projected_neg_map μ D] at h
  rw [lintegral_add_left hf,two_mul,← h]
end P21481
