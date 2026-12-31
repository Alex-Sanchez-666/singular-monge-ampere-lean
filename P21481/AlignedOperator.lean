import P21481.AxisNorm
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
open Filter Topology
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem aligned_operator_limit (D : ℕ → E →L[ℝ] E) (Q : E →L[ℝ] E)
    (R : ℕ → E ≃ₗᵢ[ℝ] E) (U : E ≃ₗᵢ[ℝ] E) (hD : Tendsto D atTop (𝓝 Q))
    (hR : Tendsto (fun n => (R n).toLinearIsometry.toContinuousLinearMap) atTop
      (𝓝 U.toLinearIsometry.toContinuousLinearMap)) :
    Tendsto (fun n => (D n).comp
      ((U.symm.trans (R n)).toLinearIsometry.toContinuousLinearMap)) atTop (𝓝 Q) := by
  let V := U.symm.toLinearIsometry.toContinuousLinearMap
  let F := fun p : (E →L[ℝ] E) × (E →L[ℝ] E) => p.1.comp (p.2.comp V)
  have hf : Continuous F := continuous_fst.clm_comp (continuous_snd.clm_comp continuous_const)
  have ht := (hf.tendsto _).comp (hD.prodMk_nhds hR)
  have he : F (Q,U.toLinearIsometry.toContinuousLinearMap) = Q := by
    ext x
    change Q (U (U.symm x)) = _
    rw [U.apply_symm_apply]
  rw [he] at ht
  exact ht
end P21481
