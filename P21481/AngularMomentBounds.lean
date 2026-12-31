import P21481.ProjectedUnitMass
open MeasureTheory Metric Set Filter Topology
open scoped RealInnerProductSpace ENNReal
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Nontrivial E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [μ.IsAddHaarMeasure]


theorem angular_moment_bounds (D : E ≃ₗ[ℝ] E) :
    0 < angularMoment μ D.toLinearMap ∧ angularMoment μ D.toLinearMap ≠ ∞ := by
  have hc : Continuous D := D.toContinuousLinearEquiv.continuous
  rw [moment_as_projected_mass μ D,Measure.map_apply hc.measurable measurableSet_ball]
  obtain ⟨r,hr,h⟩ := Metric.isOpen_iff.mp (isOpen_ball.preimage hc)
    (0:E) (by simp : (0:E) ∈ D ⁻¹' ball 0 1)
  constructor
  · apply lt_of_lt_of_le _ (measure_mono h)
    rw [singularRadialMeasure_ball μ hr]
    exact ENNReal.ofReal_pos.mpr hr
  have hi : D ⁻¹' ball (0:E) 1 ⊆ D.symm '' closedBall 0 1 :=
    fun x hx => ⟨D x,ball_subset_closedBall hx,D.symm_apply_apply x⟩
  have hk := (isCompact_closedBall (0:E) 1).image
    (show Continuous D.symm from D.symm.toContinuousLinearEquiv.continuous)
  obtain ⟨R,hR,hb⟩ := hk.isBounded.subset_closedBall_lt 0 (0:E)
  apply ne_top_of_le_ne_top _ (measure_mono (hi.trans hb))
  rw [singularRadialMeasure_closedBall μ hR]
  exact ENNReal.ofReal_ne_top
end P21481
