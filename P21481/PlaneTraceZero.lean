import P21481.PlaneFlux
import Mathlib.Analysis.Calculus.Deriv.Slope
open MeasureTheory Set Filter Topology
namespace P21481
noncomputable section

theorem planeTrace_zero {B : ℝ → ℝ → ℝ} (p : ℝ)
    (hz : B p 0 = 0) (hd : HasDerivAt (B p) 0 0) (hc : ContinuousAt (deriv (B p)) 0) :
    Tendsto (planeTrace B p) (𝓝[>] 0) (𝓝 0) := by
  have h1 := (hasDerivAt_iff_tendsto_slope_left_right.mp hd).2
  have h2 := (hc.continuousWithinAt (s:=Ioi 0)).tendsto
  rw [hd.deriv] at h2
  unfold planeTrace
  simpa only [planeTrace,slope_def_field,hz,sub_zero,abs_zero,add_zero] using h2.abs.add h1.abs

end
end P21481
