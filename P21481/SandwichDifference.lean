import P21481.SandwichNorm
import P21481.SectionPullbackTwice
import Mathlib.Analysis.InnerProductSpace.Adjoint
open Set Metric Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem sandwich_difference (L H J : E →L[ℝ] E) {t : ℝ} (ht : 0 < t) :
    ‖t • (ContinuousLinearMap.adjoint L).comp (H.comp L) -
      t • (ContinuousLinearMap.adjoint L).comp (J.comp L)‖ ≤ t * ‖L‖^2 * ‖H-J‖ := by
  have he : t • (ContinuousLinearMap.adjoint L).comp (H.comp L) -
      t • (ContinuousLinearMap.adjoint L).comp (J.comp L) =
      t • (ContinuousLinearMap.adjoint L).comp ((H-J).comp L) := by
    ext1 w
    simp [smul_sub]
  rw [he]
  exact sandwich_norm L _ ht

end P21481
