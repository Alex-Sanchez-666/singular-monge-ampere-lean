import P21481.PlanePhiUpperDP
import Mathlib.MeasureTheory.Integral.Prod
open MeasureTheory Set Filter Topology
namespace P21481
noncomputable section

theorem planePhi_measurable {c r y : ℝ} (hc : 0 < c) (hr : 0 < r) (hy : 0 < y) :
    StronglyMeasurable (fun p => planePhi c r p y) ∧
    StronglyMeasurable (fun p => deriv (planePhi c r p) y) := by
  have hc' : Continuous (fun p => planePhi c r p y) :=
    continuous_iff_continuousAt.mpr fun p => (planePhi_dp hc hy hr p).continuousAt
  refine ⟨hc'.stronglyMeasurable,?_⟩
  have hk : Continuous (planeK (r^2)) :=
    continuous_iff_continuousAt.mpr fun x => (planeK_dp (pow_pos hr 2) x).continuousAt
  have hd : Continuous (fun x => deriv (fun t => planeK (4*c*t) x) y) := by
    simp_rw [fun x => (planeK_dy hc hy x).deriv]
    exact Continuous.div (by fun_prop) (by fun_prop) (fun x => by positivity)
  have h := (hd.comp (continuous_fst.sub continuous_snd)).mul (hk.comp continuous_snd)
  simp_rw [fun p => (planePhi_dy hc hy hr p).deriv]
  exact h.stronglyMeasurable.integral_prod_right'

end
end P21481
