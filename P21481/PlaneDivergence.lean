import P21481.PlaneTestPartials
open MeasureTheory Set Filter Topology
namespace P21481
noncomputable section

/-- The horizontal flux uses the averaged inverse hyperbolic sine Q.
The derivative of the boundary trace h need not be differentiated again. -/
def planeSide (c P : ℝ) (B Q : ℝ → ℝ → ℝ) (y p : ℝ) :=
  c * (planeRow c P y p * Q y p - deriv (planeRow c P y) p * B p y / y)

def planeSource (c P : ℝ) (B Q : ℝ → ℝ → ℝ) (y p : ℝ) :=
  deriv (planeRow c P y) p * (Q y p - deriv (fun x => B x y) p / y)

theorem plane_divergence {c P y : ℝ} (hc : 0 < c) (hp : 1 < P) (hy : 0 < y)
    {B Q : ℝ → ℝ → ℝ} (p : ℝ)
    (hb : DifferentiableAt ℝ (B p) y)
    (he : HasDerivAt (deriv (B p)) (-c * deriv (Q y) p) y)
    (hx : DifferentiableAt ℝ (fun x => B x y) p)
    (hq : DifferentiableAt ℝ (Q y) p) :
    DifferentiableAt ℝ (planeFlux c P B p) y ∧
    DifferentiableAt ℝ (planeSide c P B Q y) p ∧
    deriv (planeFlux c P B p) y + deriv (planeSide c P B Q y) p = c * planeSource c P B Q y p := by
  obtain ⟨h1,h2,h3,h4⟩ := planeTest_partials hc hp hy p
  have hv := (h1.hasDerivAt.mul he).sub (h2.mul hb.hasDerivAt)
  have hh := ((h3.hasDerivAt.mul hq.hasDerivAt).sub
    ((h4.hasDerivAt.mul hx.hasDerivAt).div_const y)).const_mul c
  refine ⟨hv.differentiableAt,hh.differentiableAt,?_⟩
  have hv' : deriv (planeFlux c P B p) y = _ := hv.deriv
  have hh' : deriv (planeSide c P B Q y) p = _ := hh.deriv
  rw [hv',hh',planeSource]
  unfold planeRow
  ring

end
end P21481
