import P21481.TiltedGradient
import P21481.SectionPullbackTwice
import Mathlib.Analysis.InnerProductSpace.Adjoint
open Set Metric Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

set_option maxHeartbeats 600000 in
theorem tilted_hessian (u : E → ℝ) (L : E →L[ℝ] E) (x g : E) (t k : ℝ)
    {y : E} (h : ContDiffAt ℝ 2 u (L (y-x))) :
    fderiv ℝ (gradient (fun w => t * u (L (w-x)) + (k + ⟪g,w⟫))) y =
      t • (ContinuousLinearMap.adjoint L).comp ((fderiv ℝ (gradient u) (L (y-x))).comp L) := by
  have hL : HasFDerivAt (fun w => L (w-x)) L y := by
    simpa only [map_sub] using (L.hasFDerivAt (x := y)).sub_const (L x)
  have he : gradient (fun w => t * u (L (w-x)) + (k + ⟪g,w⟫)) =ᶠ[𝓝 y]
      fun w => t • (ContinuousLinearMap.adjoint L) (gradient u (L (w-x))) + g := by
    filter_upwards [hL.continuousAt.eventually (h.eventually (by simp))] with z hz
    exact tilted_gradient u L x g t k (hz.differentiableAt (by simp))
  let R := (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hd : DifferentiableAt ℝ (gradient u) (L (y-x)) :=
    R.differentiableAt.comp _ ((h.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp))
  rw [he.fderiv_eq]
  exact ((((ContinuousLinearMap.adjoint L).hasFDerivAt.comp y
    (hd.hasFDerivAt.comp y hL)).const_smul t).add_const g).fderiv

end P21481
