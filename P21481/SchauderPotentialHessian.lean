import P21481.SchauderPotential
import P21481.SmoothPlus
open scoped ContDiff
open MeasureTheory Metric Set Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable {B : E →L[ℝ] E} (c : ℝ) (hs : ∀ v w, ⟪B v,w⟫ = ⟪v,B w⟫)
include hs

theorem schQuad_fderiv (v : E) :
    HasFDerivAt (schQuad c B) ((2*c) • innerSL ℝ (B v)) v := by
  have h := (B.hasFDerivAt (x:=v)).inner ℝ (hasFDerivAt_id (𝕜:=ℝ) v)
  simp only [id_eq] at h
  convert h.const_mul c using 1
  · rfl
  ext w
  change 2*c * ⟪B v,w⟫ = c * (⟪B v,w⟫ + ⟪B w,v⟫)
  rw [hs w v,real_inner_comm (B v) w]
  ring

variable [FiniteDimensional ℝ E]

theorem schPotential_gradient (v : E) :
    gradient (schPotential c B) v = (schCut (schQuad c B v) * (2*c)) • B v := by
  apply ext_inner_right ℝ
  intro w
  rw [inner_gradient_left,real_inner_smul_left]
  have h := (schPrimitive_deriv _).comp_hasFDerivAt v (schQuad_fderiv c hs v)
  change fderiv ℝ (schPrimitive ∘ schQuad c B) v w = _
  rw [h.fderiv]
  change schCut (schQuad c B v) * (2*c * ⟪B v,w⟫) = _
  ring

theorem schPotential_hessian (v : E) :
    fderiv ℝ (gradient (schPotential c B)) v =
      (schCut (schQuad c B v) * (2*c)) • B +
      (deriv schCut (schQuad c B v) * (2*c)^2) • schRank (B v) (B v) := by
  have h := ((schCut.contDiff (n:=1)).differentiable one_ne_zero
    (schQuad c B v)).hasDerivAt.comp_hasFDerivAt v (schQuad_fderiv c hs v)
  have hd := (h.mul_const (2*c)).smul (B.hasFDerivAt (x:=v))
  rw [show gradient (schPotential c B) = _ from funext (schPotential_gradient c hs)]
  refine hd.fderiv.trans ?_
  ext w
  simp only [add_apply,smul_apply,ContinuousLinearMap.smulRight_apply,
    Function.comp_apply,schRank_apply,smul_eq_mul,smul_smul]
  rw [show innerSL ℝ (B v) w = ⟪B v,w⟫ by rfl]
  module

end P21481
