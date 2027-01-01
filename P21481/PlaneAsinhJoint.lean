import P21481.PlaneGreenNormalized
import P21481.PlaneKernelUniform
import P21481.PlaneKernelSecondUniform
open MeasureTheory Set Filter Topology
namespace P21481
noncomputable section


variable {U X Y : ℝ × ℝ → ℝ} {T : ℝ → ℝ → ℝ}


/-- The horizontal entry of the classical Hessian is continuous off the axis. -/
def PlaneXX (X : ℝ × ℝ → ℝ) (z : ℝ × ℝ) := fderiv ℝ X z (1,0)

theorem plane_asinh_joint {c : ℝ} (h : PlaneCoordinates U X Y T)
    (he : PlaneHessian c X Y)
    (ha : ∀ x y : ℝ, y ≠ 0 → ContinuousAt (PlaneXX X) (x,y))
    {y : ℝ} (hy : y ≠ 0) (p : ℝ) :
    ContinuousAt (fun z : ℝ × ℝ => planeAsinh T z.1 z.2) (y,p) ∧
    ContinuousAt (fun z : ℝ × ℝ => deriv (planeAsinh T z.1) z.2) (y,p) := by
  let f := fun z : ℝ × ℝ => T z.2 z.1
  have hf : Continuous f := h.continuous.comp (continuous_snd.prodMk continuous_fst)
  have hh (t q : ℝ) (ht : t ≠ 0) :
      0 < PlaneXX X (T q t,t) ∧ deriv (planeAsinh T t) q =
        (1 / PlaneXX X (T q t,t)) / Real.sqrt ((T q t)^2+t^2) := by
    obtain ⟨a,b,d,ha',hx,_,_⟩ := he (T q t) t ht
    have hxx : PlaneXX X (T q t,t) = a := by
      rw [PlaneXX,hx.fderiv,planeCovector_apply]
      simp
    rw [hxx]
    exact ⟨ha',(plane_arsinh_deriv ht (plane_inverse_derivatives h ha' hx).1).deriv⟩
  constructor
  · exact Real.continuous_arsinh.continuousAt.comp
      (hf.continuousAt.div continuousAt_fst.abs (abs_ne_zero.mpr hy))
  have hc : ContinuousAt (fun z : ℝ × ℝ => PlaneXX X (f z,z.1)) (y,p) :=
    (ha _ _ hy).comp (f := fun z : ℝ × ℝ => (f z,z.1)) (x := (y,p)) (hf.prodMk continuous_fst).continuousAt
  have hd : ContinuousAt (fun z : ℝ × ℝ =>
      (1 / PlaneXX X (f z,z.1)) / Real.sqrt ((f z)^2+z.1^2)) (y,p) := by
    apply (continuousAt_const.div hc (hh y p hy).1.ne').div
    · fun_prop
    change Real.sqrt ((T p y)^2+y^2) ≠ 0
    positivity
  apply hd.congr
  filter_upwards [continuousAt_fst.eventually (eventually_ne_nhds hy)] with z hz
  exact (hh _ _ hz).2.symm

end
end P21481
