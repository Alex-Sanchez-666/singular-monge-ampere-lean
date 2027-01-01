import P21481.PlaneFluxesJoint
import P21481.PlanePotentialContinuous
import P21481.PlaneRectangleIntegrable
open MeasureTheory Set Filter Topology
namespace P21481
noncomputable section

variable {U X Y : ℝ × ℝ → ℝ} {T : ℝ → ℝ → ℝ}


theorem plane_box_integrable {c P a b u v : ℝ} (hc : 0 < c) (hp : 1 < P)
    (h : PlaneCoordinates U X Y T) (hx : Continuous X) (he : PlaneHessian c X Y)
    (hxx : ∀ x y : ℝ, y ≠ 0 → ContinuousAt (PlaneXX X) (x,y))
    (ha : 0 < a) :
    PlaneBoxIntegrable c P (planeAverage (planeLegendre U T)) (planeQ T) a b u v := by
  have hf {y : ℝ} (hy : 0 < y) (p : ℝ) :=
    plane_fluxes_joint hc hp h (plane_potential_continuous h hx) he hxx hy p
  exact ⟨plane_rectangle_integrable ha (fun _ hy p => (hf hy p).1),
    plane_rectangle_integrable ha (fun _ hy p => (hf hy p).2)⟩

end
end P21481
