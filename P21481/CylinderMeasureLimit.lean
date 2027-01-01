import P21481.CylinderScaleMass
import P21481.CylinderTestLimit
import P21481.ProjectedOpenMass
import P21481.CylinderRestriction
import P21481.OpenConjugate
open MeasureTheory Set Metric Filter Topology
open scoped ENNReal Pointwise RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

variable [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

variable [Nontrivial E]

theorem cylinder_measure_finite (V : Submodule ℝ E) (hv : 2 ≤ Module.finrank ℝ V)
    (d : ℝ) :
    IsLocallyFiniteMeasure (ENNReal.ofReal d • (singularRadialMeasure μ).map V.starProjection) := by
  have hr : LinearMap.range V.starProjection.toLinearMap = V := by
    ext x
    constructor
    · rintro ⟨y,rfl⟩
      exact V.starProjection_apply_mem y
    intro hx
    exact ⟨x,V.starProjection_eq_self_iff.mpr hx⟩
  constructor
  intro x
  let R := ‖x‖ + 1
  refine ⟨closedBall (0:E) R,mem_of_superset (isOpen_ball.mem_nhds
    (mem_ball_zero_iff.mpr (by unfold R; linarith : ‖x‖ < R))) ball_subset_closedBall,?_⟩
  rw [Measure.smul_apply,smul_eq_mul,Measure.map_apply V.starProjection.continuous.measurable
    measurableSet_closedBall]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (lt_top_iff_ne_top.mpr (projected_cylinder_finite μ _ (by rwa [hr]) R))

theorem cylinder_measure_limit (V : Submodule ℝ E) {k : ℕ}
    (hv : Module.finrank ℝ V = k) (hk : 2 ≤ k) (d : ℝ)
    {t : ℕ → ℝ} (ht : Tendsto t atTop atTop) :
    CompactTestLimit (fun i => ENNReal.ofReal d • (singularRadialMeasure μ).map
      (V.starProjection + ((t i)^((1:ℝ)/((k:ℝ)+1)))⁻¹ • Vᗮ.starProjection))
      (ENNReal.ofReal d • (singularRadialMeasure μ).map V.starProjection) := by
  have hb : Tendsto (fun i => ((t i)^((1:ℝ)/((k:ℝ)+1)))⁻¹) atTop (𝓝 0) :=
    ((tendsto_rpow_atTop (by positivity : 0 < (1:ℝ)/((k:ℝ)+1))).comp ht).inv_tendsto_atTop
  intro g hg hcs hgn
  simp only [lintegral_smul_measure,smul_eq_mul]
  exact ENNReal.Tendsto.const_mul (cylinder_test_limit μ V (by omega) hb g hg hcs hgn)
    (Or.inr ENNReal.ofReal_ne_top)

end P21481
