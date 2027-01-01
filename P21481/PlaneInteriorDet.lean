import P21481.StrictInteriorTwo
import P21481.PlaneLocalMass
import P21481.BallDensity
open MeasureTheory Set Metric Filter Topology
open scoped RealInnerProductSpace ENNReal
namespace P21481
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem plane_interior_det [Nontrivial E] (μ : Measure E) [μ.IsAddHaarMeasure]
    (reg : StrictInteriorTwo μ) (hd : Module.finrank ℝ E = 2)
    (u : EntirePotential μ) {D : ℝ} (hD : 0 < D)
    (hu : u.ν = ENNReal.ofReal D • singularRadialMeasure μ)
    (hs : StrictConvexOn ℝ univ u.f) {x : E} (hx : x ≠ 0) :
    ContDiffAt ℝ 2 u.f x ∧ |(fderiv ℝ (gradient u.f) x).det| =
      D/(2*μ.real (ball (0:E) 1))/‖x‖ := by
  have hv : 0 < μ.real (ball (0:E) 1) := inv_pos.mp (ball_density_pos μ)
  refine strict_interior_det μ (ρ := fun z => D/(2*μ.real (ball (0:E) 1))/‖z‖)
    reg hs (fun ho => plane_local_mass μ hd u hD hu ho) (by positivity) ?_
  filter_upwards [eventually_ne_nhds hx] with z hz
  exact contDiffAt_const.div (contDiffAt_norm ℝ hz) (norm_ne_zero_iff.mpr hz)
end
end P21481
