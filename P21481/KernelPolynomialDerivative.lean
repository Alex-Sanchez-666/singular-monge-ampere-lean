import P21481.KernelDirectionalDerivative
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import P21481.HessianKernelLimit
open TopologicalSpace Metric Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem kernelD_linear (a b : E) :
    kernelD a (fun x => ⟪b,x⟫) = fun _ => ⟪b,a⟫ := by
  funext x
  exact congrArg (fun L : E →L[ℝ] ℝ => L a) ((innerSL ℝ b).hasFDerivAt (x := x)).fderiv

theorem kernelD_quadratic (a : E) {C : E →L[ℝ] E} (hs : C.toLinearMap.IsSymmetric) :
    kernelD a (fun x => ⟪C x,x⟫ / 2) = fun x => ⟪C a,x⟫ := by
  funext x
  have h := (C.hasFDerivAt (x := x)).inner ℝ (hasFDerivAt_id (𝕜 := ℝ) x)
  simp only [id_eq] at h
  unfold kernelD
  simp only [div_eq_mul_inv]
  rw [(h.mul_const (2:ℝ)⁻¹).fderiv]
  change (2:ℝ)⁻¹ * (⟪C x,a⟫ + ⟪C a,x⟫) = ⟪C a,x⟫
  have he : ⟪C x,a⟫ = ⟪C a,x⟫ := (hs x a).trans (real_inner_comm _ _)
  rw [he]
  ring

end P21481
