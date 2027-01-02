import P21481.EntireWeakLimit
import P21481.CylinderOfLiouville
open MeasureTheory Set Metric Filter Topology
open scoped ENNReal Pointwise RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
open TopologicalSpace

variable [Nontrivial E] [MeasurableSpace E] [BorelSpace E]

theorem cylinder_of_liouville_intrinsic
    (u : EntirePotential (volume : Measure E)) {D : ℝ} (hD : 0 < D)
    (hu : u.ν = ENNReal.ofReal D • singularRadialMeasure volume)
    (V : Submodule ℝ E) {k : ℕ} (hv : Module.finrank ℝ V = k) (hk : 2 ≤ k)
    (hg : ∃ a > (0:ℝ), ∃ b : ℝ, ∀ᶠ R : ℝ in atTop,
      a * R^(1+1/(k:ℝ)) ≤ sphereMaximum u.f R ∧
      sphereMaximum u.f R ≤ b * R^(1+1/(k:ℝ)))
    (hp : TendstoLocallyUniformly (fun R : ℝ => fun x => u.f (R • x) / sphereMaximum u.f R)
      (fun x => ‖V.orthogonalProjectionOnto x‖^(1+1/(k:ℝ))) atTop)
    (hs : ∃ J : Set Vᗮ, IsCompact J ∧ Convex ℝ J ∧ (interior J).Nonempty ∧
      closure (slopeImage univ u.f univ) = (V : Set E) + Vᗮ.subtype '' J) :
    let J := closure (Vᗮ.orthogonalProjectionOnto '' dualEffective u.f)
    IsCompact J ∧ Convex ℝ J ∧ (interior J).Nonempty ∧
      closure (dualEffective u.f) = (V : Set E) + Vᗮ.subtype '' J ∧
      TendstoLocallyUniformly (cylinderPotential V u.f k) (cylinderProfile V J k D) atTop := by
  exact cylinder_of_liouville (alexandrov_weak_continuity_proved volume) u hD hu V hv hk hg hp hs
end P21481
