import P21481.PlaneSchur
open MeasureTheory Set Filter Topology
namespace P21481
noncomputable section

variable {U X Y : ℝ × ℝ → ℝ} {T : ℝ → ℝ → ℝ}

theorem plane_transformed_equation {c : ℝ} (h : PlaneCoordinates U X Y T)
    (he : PlaneHessian c X Y) :
    PlaneEquation c (planeAverage (planeLegendre U T)) (planeQ T) := by
  intro y hy p
  obtain ⟨hq,h1⟩ := plane_schur h he hy.ne' p
  obtain ⟨hn,h2⟩ := plane_schur h he (neg_ne_zero.mpr hy.ne') p
  have hd : Differentiable ℝ (planeLegendre U T p) :=
    fun t => (plane_legendre_dy h p t).differentiableAt
  have hQ : HasDerivAt (planeQ T y)
      ((deriv (planeAsinh T y) p + deriv (planeAsinh T (-y)) p)/2) p :=
    (hq.hasDerivAt.add hn.hasDerivAt).div_const 2
  refine ⟨(planeAverage_dy p hd y).differentiableAt,?_,?_,hQ.differentiableAt⟩
  · have hneg : HasDerivAt (fun t => deriv (planeLegendre U T p) (-t))
        (-(-c * deriv (planeAsinh T (-y)) p)) y := by
      simpa only [Function.comp_def,mul_neg_one] using h2.comp y (hasDerivAt_id' y).neg
    have hh : deriv (planeAverage (planeLegendre U T) p) = _ :=
      funext fun t => (planeAverage_dy p hd t).deriv
    rw [hh,hQ.deriv]
    exact ((h1.sub hneg).div_const 2).congr_deriv (by ring)
  exact ((((plane_legendre_dp h p y).add (plane_legendre_dp h p (-y))).div_const 2).sub
    (plane_legendre_dp h p 0)).differentiableAt

theorem plane_transformed_source {c P y : ℝ} (h : PlaneCoordinates U X Y T)
    (hy : 0 < y) (p : ℝ) :
    planeSource c P (planeAverage (planeLegendre U T)) (planeQ T) y p =
      deriv (planeRow c P y) p *
        ((Real.arsinh (T p y / y) - (T p y - T p 0)/y +
          (Real.arsinh (T p (-y) / y) - (T p (-y) - T p 0)/y))/2) := by
  have hh : HasDerivAt (fun x => planeAverage (planeLegendre U T) x y)
      ((T p y + T p (-y))/2 - T p 0) p :=
    (((plane_legendre_dp h p y).add (plane_legendre_dp h p (-y))).div_const 2).sub
      (plane_legendre_dp h p 0)
  rw [planeSource,hh.deriv,planeQ,planeAsinh,planeAsinh,abs_neg,abs_of_pos hy]
  ring

end
end P21481
