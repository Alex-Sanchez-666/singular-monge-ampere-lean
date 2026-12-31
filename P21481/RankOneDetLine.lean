import P21481.JacobianSmooth
import P21481.RankDet
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
open MeasureTheory Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Test the determinant on the positive rank-one direction v ⊗ v. -/
theorem rank_one_det_line (A : E →L[ℝ] E) (y : E) (s : ℝ) :
    (A + s • (innerSL ℝ (A y)).smulRight (A y)).det =
      A.det * (1 + s * ⟪A y,y⟫) := by
  let f := s • (innerSL ℝ (A y)).toLinearMap
  have he : (A + s • (innerSL ℝ (A y)).smulRight (A y)).toLinearMap =
      A.toLinearMap.comp (LinearMap.id + f.smulRight y) := by
    ext v
    simp [f,smul_smul]
  change LinearMap.det (A + s • (innerSL ℝ (A y)).smulRight (A y)).toLinearMap = _
  rw [he,LinearMap.det_comp,det_rank_update]
  rfl

end P21481
