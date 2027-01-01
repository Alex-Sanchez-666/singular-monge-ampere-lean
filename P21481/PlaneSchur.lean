import P21481.PlaneInverse
import P21481.PlaneEnvelope
import P21481.PlaneArsinh
open MeasureTheory Set Filter Topology
namespace P21481
noncomputable section

variable {U X Y : ℝ × ℝ → ℝ} {T : ℝ → ℝ → ℝ}

theorem plane_schur {c y : ℝ} (h : PlaneCoordinates U X Y T) (he : PlaneHessian c X Y)
    (hy : y ≠ 0) (p : ℝ) :
    DifferentiableAt ℝ (planeAsinh T y) p ∧
    HasDerivAt (deriv (planeLegendre U T p)) (-c * deriv (planeAsinh T y) p) y := by
  obtain ⟨a,b,d,ha,hx,hv,hd⟩ := he (T p y) y hy
  obtain ⟨hp,ht⟩ := plane_inverse_derivatives h ha hx
  have hf : HasDerivAt (planeAsinh T y) ((1/a)/Real.sqrt ((T p y)^2+y^2)) p :=
    plane_arsinh_deriv hy hp
  refine ⟨hf.differentiableAt,?_⟩
  have hh : deriv (planeLegendre U T p) = fun t => -Y (T p t,t) :=
    funext fun t => (plane_legendre_dy h p t).deriv
  rw [hh,hf.deriv]
  have hh' := (hv.comp_hasDerivAt (f:=fun t => (T p t,t)) y (ht.prodMk (hasDerivAt_id' y))).neg
  apply hh'.congr_deriv
  rw [planeCovector_apply]
  change -(b*(-b/a)+d*1) = _
  calc
    _ = -(a*d-b^2)/a := by field_simp; ring
    _ = _ := by rw [hd]; ring

end
end P21481
