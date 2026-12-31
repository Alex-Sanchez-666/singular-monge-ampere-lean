import P21481.AngularSmooth
import P21481.LineJet
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
open Set Metric Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {A B : E →ₗ[ℝ] E}

open scoped ContDiff
theorem c2_hessian_form {g : E → ℝ} {z : E} (hg : ContDiffAt ℝ 2 g z) :
    (fderiv ℝ (gradient g) z).toLinearMap.IsSymmetric ∧
    ∀ v, ⟪fderiv ℝ (gradient g) z v,v⟫ = lineSecond g z v := by
  let L := (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hd := ((hg.fderiv_right (m:=1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
  have he : fderiv ℝ (gradient g) z = L.comp (fderiv ℝ (fderiv ℝ g) z) :=
    (L.hasFDerivAt.comp z hd).fderiv
  have hp (v w : E) : ⟪fderiv ℝ (gradient g) z v,w⟫ = fderiv ℝ (fderiv ℝ g) z v w := by
    rw [he,ContinuousLinearMap.comp_apply]
    change (InnerProductSpace.toDual ℝ E ((InnerProductSpace.toDual ℝ E).symm
      (fderiv ℝ (fderiv ℝ g) z v))) w = _
    rw [LinearIsometryEquiv.apply_symm_apply]
  refine ⟨?_,fun v => hp v v⟩
  intro v w
  rw [ContinuousLinearMap.coe_coe,real_inner_comm _ v,hp,hp]
  exact hg.isSymmSndFDerivAt (by norm_num) v w
end P21481
