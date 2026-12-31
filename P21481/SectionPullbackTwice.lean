import P21481.AlexandrovInteriorHalf
import P21481.RemovePlane
open Set Metric
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem section_pullback_twice {x y : E} {v : E → ℝ} {L : E ≃ₗ[ℝ] E}
    {t C : ℝ} (ht : 0 < t)
    (hr : InteriorHalfEstimate (fun z => v (x + L.symm z) / t) C)
    (hy : L (y-x) ∈ ball (0:E) (1/2)) (g : E) (k : ℝ) :
    ContDiffAt ℝ 2 (fun w => v w + (k + ⟪g,w⟫)) y := by
  have hL : ContDiffAt ℝ 2 (fun w => L (w-x)) y :=
    L.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.contDiffAt.comp y
      (contDiffAt_id.sub contDiffAt_const)
  have h := (hr.1 _ hy).1.comp y hL
  have he : v = fun w => t * (v (x + L.symm (L (w-x))) / t) := by
    funext w
    rw [L.symm_apply_apply,add_comm x,sub_add_cancel,mul_div_cancel₀ _ ht.ne']
  have hv : ContDiffAt ℝ 2 v y := by
    rw [he]
    exact contDiffAt_const.mul h
  exact hv.add (contDiffAt_const.add (innerSL ℝ g).contDiff.contDiffAt)

end P21481
