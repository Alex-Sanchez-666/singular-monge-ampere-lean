import P21481.PlaneFlux
import P21481.PlanePhiMeasurable
open MeasureTheory Set Filter Topology
namespace P21481
noncomputable section

theorem planeFlux_measurable {c P y : ℝ} (hc : 0 < c) (hp : 1 < P) (hy : 0 < y)
    {B : ℝ → ℝ → ℝ} (hb : StronglyMeasurable (fun p => B p y))
    (hd : StronglyMeasurable (fun p => deriv (B p) y)) :
    StronglyMeasurable (fun p => planeFlux c P B p y) := by
  have hp' := zero_lt_one.trans hp
  obtain ⟨h1,h2⟩ := planePhi_measurable hc hp' hy
  obtain ⟨h3,h4⟩ := planePhi_measurable hc one_pos hy
  have he (p : ℝ) : deriv (planeTest c P p) y =
      deriv (planePhi c P p) y - deriv (planePhi c 1 p) y :=
    deriv_sub (planePhi_dy hc hy hp' p).differentiableAt (planePhi_dy hc hy one_pos p).differentiableAt
  simp_rw [planeFlux,he]
  exact ((h1.sub h3).mul hd).sub ((h2.sub h4).mul hb)

end
end P21481
