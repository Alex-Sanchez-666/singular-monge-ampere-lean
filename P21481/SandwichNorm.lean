import P21481.SectionPullbackTwice
import Mathlib.Analysis.InnerProductSpace.Adjoint
open Set Metric Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem sandwich_norm (L H : E →L[ℝ] E) {t : ℝ} (ht : 0 < t) :
    ‖t • (ContinuousLinearMap.adjoint L).comp (H.comp L)‖ ≤ t * ‖L‖^2 * ‖H‖ := by
  rw [norm_smul,Real.norm_of_nonneg ht.le]
  refine (mul_le_mul_of_nonneg_left ((ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul_of_nonneg_left (H.opNorm_comp_le L) (norm_nonneg _))) ht.le).trans ?_
  rw [LinearIsometryEquiv.norm_map]
  exact le_of_eq (by ring)

end P21481
