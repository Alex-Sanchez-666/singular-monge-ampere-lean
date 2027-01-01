import P21481.PlaneChartSlope
import P21481.SmoothSlopeImage
open Set Metric Filter Topology
open scoped RealInnerProductSpace
namespace P21481
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem plane_gradient_jet {f : E → ℝ} (e w v : E) (z : ℝ × ℝ)
    (hf : ContDiffAt ℝ 2 f (planeChart e w z)) :
    HasFDerivAt (planeGradient f e w v)
      (planeCovector ⟪fderiv ℝ (gradient f) (planeChart e w z) e,v⟫
        ⟪fderiv ℝ (gradient f) (planeChart e w z) w,v⟫) z ∧
    ContinuousAt (PlaneXX (planeGradient f e w v)) z := by
  let L := (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight e +
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight w
  have heq : planeGradient f e w v = (innerSL ℝ v) ∘ (gradient f) ∘ L := by
    funext t
    exact real_inner_comm _ _
  rw [heq]
  have hg : ContDiffAt ℝ 1 (gradient f) (L z) := gradient_c_one hf
  have hc := (innerSL ℝ v).contDiff.contDiffAt.comp z (hg.comp z L.contDiff.contDiffAt)
  refine ⟨?_,(hc.fderiv_right (m := 0) (by simp)).continuousAt.clm_apply continuousAt_const⟩
  have hd := (innerSL ℝ v).hasFDerivAt.comp z
    ((hg.differentiableAt one_ne_zero).hasFDerivAt.comp z L.hasFDerivAt)
  suffices h : planeCovector ⟪fderiv ℝ (gradient f) (planeChart e w z) e,v⟫
      ⟪fderiv ℝ (gradient f) (planeChart e w z) w,v⟫ =
      (innerSL ℝ v).comp ((fderiv ℝ (gradient f) (L z)).comp L) by
    rw [h]
    exact hd
  apply ContinuousLinearMap.ext
  intro t
  change _ = ⟪v,fderiv ℝ (gradient f) (planeChart e w z) (t.1 • e + t.2 • w)⟫
  rw [real_inner_comm (fderiv ℝ (gradient f) (planeChart e w z) (t.1 • e + t.2 • w)) v,map_add,map_smul,map_smul,inner_add_left,real_inner_smul_left,
    real_inner_smul_left,planeCovector_apply,mul_comm _ t.1,mul_comm _ t.2]

end
end P21481
