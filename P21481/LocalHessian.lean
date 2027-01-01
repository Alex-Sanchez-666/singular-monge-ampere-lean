import P21481.ConvexHessianNonneg
import P21481.SmoothSlopeImage
import P21481.AngularSmooth
import P21481.LineJet
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
open Set Metric Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
theorem local_hessian_symm {g : E → ℝ} {z : E} (hg : ContDiffAt ℝ 2 g z) :
    (fderiv ℝ (gradient g) z).toLinearMap.IsSymmetric := by
  let L := (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hd := ((hg.fderiv_right (m:=1) (by norm_num)).differentiableAt (by simp)).hasFDerivAt
  have he : fderiv ℝ (gradient g) z = L.comp (fderiv ℝ (fderiv ℝ g) z) :=
    (L.hasFDerivAt.comp z hd).fderiv
  have hp (v w : E) : ⟪fderiv ℝ (gradient g) z v,w⟫ = fderiv ℝ (fderiv ℝ g) z v w := by
    rw [he,ContinuousLinearMap.comp_apply]
    change (InnerProductSpace.toDual ℝ E ((InnerProductSpace.toDual ℝ E).symm
      (fderiv ℝ (fderiv ℝ g) z v))) w = _
    rw [LinearIsometryEquiv.apply_symm_apply]
  intro v w
  rw [ContinuousLinearMap.coe_coe,real_inner_comm _ v,hp,hp]
  exact hg.isSymmSndFDerivAt (by norm_num) v w

theorem entire_hessian_nonneg_at {V : E → ℝ} (hc : ConvexOn ℝ univ V)
    (hv : Differentiable ℝ V) {x : E} (hx : ContDiffAt ℝ 2 V x) (v : E) :
    0 ≤ ⟪fderiv ℝ (gradient V) x v,v⟫ := by
  have hg := gradient_c_one hx
  have hs (y : E) := gradient_slope isOpen_univ hc (mem_univ y) (hv y)
  have ht := (((hg.differentiableAt one_ne_zero).hasFDerivAt).hasLineDerivAt v).tendsto_slope_zero_right
  apply ge_of_tendsto (ht.inner (𝕜 := ℝ) (tendsto_const_nhds (x := v)))
  filter_upwards [self_mem_nhdsWithin] with t h
  change 0 < t at h
  have h1 := hs x (x + t • v) (mem_univ _)
  have h2 := hs (x + t • v) x (mem_univ _)
  rw [add_sub_cancel_left,real_inner_smul_right] at h1
  rw [← neg_sub,add_sub_cancel_left,inner_neg_right,real_inner_smul_right] at h2
  simp only [real_inner_smul_left,inner_sub_left]
  apply mul_nonneg (inv_nonneg.mpr h.le)
  apply nonneg_of_mul_nonneg_right _ h
  linarith only [h1,h2]

end P21481
