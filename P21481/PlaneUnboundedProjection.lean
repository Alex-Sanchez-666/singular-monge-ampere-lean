import P21481.PlaneExactVolumeFloor
import P21481.PlaneLogObstruction
import P21481.CylinderSectionVolume
open MeasureTheory Set Metric Filter Topology Real
open scoped ENNReal InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [μ.IsAddHaarMeasure]

theorem plane_unbounded_projection (u : EntirePotential μ)
    {D : ℝ} (hD : 0 < D) (hu : u.ν = ENNReal.ofReal D • singularRadialMeasure μ)
    {C : ℝ} (hC : 0 < C)
    (hl : Tendsto (fun t => diam (sectionAt univ u.f t)/√(t/log t)) atTop (𝓝 C))
    (V : Submodule ℝ E) (hv : Module.finrank ℝ V = 1) :
    ¬ Bornology.IsBounded (Vᗮ.orthogonalProjectionOnto '' dualEffective u.f) := by
  intro h
  obtain ⟨A,hA,ha⟩ := cylinder_section_volume μ V u.nonneg u.convex h.isCompact_closure
  apply plane_log_obstruction hD hA hC hl
  filter_upwards [eventually_gt_atTop 0] with t ht
  intro hd
  apply (plane_exact_volume_floor u hD hu ht hd).trans
  simpa only [hv,pow_one] using ha t ht hd
end P21481
