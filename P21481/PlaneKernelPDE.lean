import P21481.PlaneKernelHorizontal
import P21481.PlaneKernelVertical
open Set Filter Topology
namespace P21481
noncomputable section

/-- The homogeneous equation for the boundary kernel with width 2√(cy). -/
theorem planeK_equation {c y : ℝ} (hc : 0 < c) (hy : 0 < y) (p : ℝ) :
    deriv (deriv (fun t => planeK (4*c*t) p)) y +
      c/y * deriv (deriv (planeK (4*c*y))) p = 0 := by
  rw [(planeK_dyy hc hy p).deriv,(planeK_dpp (by positivity : 0 < 4*c*y) p).deriv]
  have hr : 0 < Real.sqrt (p^2+4*c*y) := by positivity
  field_simp
  ring

theorem planeK_height_bound {c y : ℝ} (hc : 0 < c) (hy : 0 < y) (p : ℝ) :
    |y * deriv (fun t => planeK (4*c*t) p) y| ≤ planeK (4*c*y) p := by
  have hp : 0 < p^2+4*c*y := by positivity
  have hr := Real.sqrt_pos.mpr hp
  rw [(planeK_dy hc hy p).deriv,abs_mul,abs_div,abs_mul,abs_of_pos hy,
    abs_of_pos (by positivity : 0 < 4*c),abs_of_pos (by positivity : 0 < 4*Real.sqrt (p^2+4*c*y)^5),
    planeK]
  field_simp
  rw [show y*4*c = 4*c*y by ring,Real.sq_sqrt hp.le]
  have h : |2*p^2-4*c*y| ≤ 2*(p^2+4*c*y) := by
    apply abs_le.mpr
    constructor <;> nlinarith [mul_pos hc hy,sq_nonneg p]
  linarith

end
end P21481
