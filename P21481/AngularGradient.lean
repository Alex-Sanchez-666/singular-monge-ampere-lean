import P21481.AngularPotential
import P21481.RayMonoDerivative
import P21481.AngleDerivative
open Set Metric Filter Topology
open scoped RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {V : Submodule ℝ E} {e x y : E} {W : Set V}
variable {l a : ℕ} {f : V → ℝ} {D : V → V}

theorem angularPotential_deriv (l a : ℕ) (hb : 0 < ⟪e,y⟫)
    (hf : HasFDerivAt f (innerSL ℝ (D (sectionAngle V e y))) (sectionAngle V e y)) :
    HasFDerivAt (angularPotential e l a f) (innerSL ℝ (angularRank e l a f D y)) y := by
  have h := hf.comp y (sectionAngle_deriv V hb)
  apply ((rayMono_deriv hb l a).mul h).congr_fderiv
  ext1 z
  simp only [angularRank,angularTerm,angularWeight,angularEuler,Function.comp_apply,
    ContinuousLinearMap.comp_apply,add_apply,smul_apply,smul_eq_mul,innerSL_apply_apply,
    angleDerivative_pair,real_inner_smul_left,inner_add_left,inner_sub_left,rayLog,sub_apply]
  have hy := ray_ne_zero hb
  field_simp
  ring
end P21481
