import P21481.WeightedVarianceOfSmoothGlobal
import P21481.GradientHessian
open Metric Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ENNReal
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

noncomputable def fullPotential (U V : E → ℝ) (δ : ℝ) : E → ℝ :=
  U + V + (δ / 2) • (fun x => ‖x‖^2)

omit [FiniteDimensional ℝ E] [InnerProductSpace ℝ E] in
theorem fullPotential_weight (U V : E → ℝ) (δ : ℝ) (x : E) :
    Real.exp (-fullPotential U V δ x) = compactWeight U V δ x := by
  simp only [fullPotential,Pi.add_apply,Pi.smul_apply,smul_eq_mul,compactWeight]
  congr 1
  ring

theorem fullPotential_gradient {U V : E → ℝ} (hu : ContDiff ℝ 2 U) (hv : ContDiff ℝ 2 V)
    (δ : ℝ) : gradient (fullPotential U V δ) =
      gradient U + gradient V + δ • (id : E → E) := by
  funext x
  apply ext_inner_right ℝ
  intro v
  have hn : DifferentiableAt ℝ ((δ/2) • (fun y : E => ‖y‖^2)) x :=
    ((contDiff_const (c := δ/2)).smul (contDiff_norm_sq ℝ (n := 1))).differentiable one_ne_zero x
  have hU := hu.differentiable (by norm_num) x
  have hV := hv.differentiable (by norm_num) x
  rw [inner_gradient_left,fullPotential,fderiv_add (hU.add hV) hn,fderiv_add hU hV,
    fderiv_const_smul_field]
  simp only [Pi.add_apply,Pi.smul_apply,id_eq,add_apply,
    smul_apply,inner_add_left,real_inner_smul_left,inner_gradient_left,
    fderiv_norm_sq_apply,innerSL_apply_apply,smul_eq_mul]
  ring

theorem fullPotential_hessian {U V : E → ℝ} (hu : ContDiff ℝ 2 U) (hv : ContDiff ℝ 2 V)
    (δ : ℝ) (x v : E) :
    fderiv ℝ (gradient (fullPotential U V δ)) x v =
      fderiv ℝ (gradient U) x v + fderiv ℝ (gradient V) x v + δ • v := by
  have hg (g : E → ℝ) (h : ContDiff ℝ 2 g) : DifferentiableAt ℝ (gradient g) x := by
    have hc : ContDiff ℝ 1 (gradient g) :=
      (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.comp
        (h.fderiv_right (by norm_num))
    exact hc.differentiable one_ne_zero x
  have hi : DifferentiableAt ℝ (δ • (id : E → E)) x := differentiableAt_id.const_smul δ
  rw [fullPotential_gradient hu hv,fderiv_add ((hg U hu).add (hg V hv)) hi,
    fderiv_add (hg U hu) (hg V hv),fderiv_const_smul_field]
  simp

end P21481
