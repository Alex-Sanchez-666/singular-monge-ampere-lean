import P21481.PlaneKernelConvolution
import P21481.PlaneKernelBound
open MeasureTheory Set Filter Topology
namespace P21481
noncomputable section

theorem planeK_approximation {r L : ℝ} (hr : 0 < r) (hL : 0 < L) (p : ℝ) :
    |(∫ q, planeK (L^2) (p-q) * planeK (r^2) q) - planeK (L^2) p| ≤
      3*r/(2*L^2) := by
  have hl := pow_pos hL 2
  have h := planeK_convolution_error (pow_pos hr 2)
    (fun x => (planeK_dp hl x).differentiableAt) (planeK_dp_bound hl) p
  rw [Real.sqrt_sq hr.le] at h
  exact h.trans_eq (by ring)

end
end P21481
