import Mathlib.Analysis.Convex.Deriv
open Set
namespace P21481

theorem concave_right_derivative {H : ℝ → ℝ} (hc : ConcaveOn ℝ (Ioi 0) H)
    {v : ℝ} (hv : 0 < v) :
    HasDerivWithinAt H (derivWithin H (Ioi v) v) (Ioi v) v := by
  have h : v ∈ interior (Ioi (0:ℝ)) := by rwa [isOpen_Ioi.interior_eq]
  have hh : DifferentiableWithinAt ℝ H (Ioi v) v := by
    simpa using (hc.neg.differentiableWithinAt_Ioi_of_mem_interior h).neg
  exact hh.hasDerivWithinAt

end P21481
