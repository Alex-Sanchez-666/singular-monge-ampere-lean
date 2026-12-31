import P21481.SectionPullbackTwice
import Mathlib.Analysis.InnerProductSpace.Adjoint
open Set Metric Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem tilted_gradient (u : E → ℝ) (L : E →L[ℝ] E) (x g : E) (t k : ℝ)
    {y : E} (h : DifferentiableAt ℝ u (L (y-x))) :
    gradient (fun w => t * u (L (w-x)) + (k + ⟪g,w⟫)) y =
      t • (ContinuousLinearMap.adjoint L) (gradient u (L (y-x))) + g := by
  have hL : HasFDerivAt (fun w => L (w-x)) L y := by
    simpa only [map_sub] using (L.hasFDerivAt (x := y)).sub_const (L x)
  have hd := ((h.hasFDerivAt.comp y hL).const_mul t).add
    (((innerSL ℝ g).hasFDerivAt (x := y)).const_add k)
  apply ext_inner_right ℝ
  intro w
  rw [inner_gradient_left,inner_add_left,real_inner_smul_left,
    ContinuousLinearMap.adjoint_inner_left,inner_gradient_left]
  exact congrArg (fun A : E →L[ℝ] ℝ => A w) hd.fderiv

end P21481
