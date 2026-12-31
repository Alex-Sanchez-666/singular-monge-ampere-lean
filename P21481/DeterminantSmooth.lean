import P21481.JacobianSmooth
import P21481.RankDet
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
open MeasureTheory Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem determinant_smooth :
    ContDiff ℝ ∞ (fun A : E →L[ℝ] E => A.det) := by
  classical
  apply contDiff_iff_contDiffAt.mpr
  intro x
  let b := Module.finBasis ℝ E
  have hd (A : E →L[ℝ] E) : A.det = (LinearMap.toMatrix b b A.toLinearMap).det :=
    (LinearMap.det_toMatrix b A.toLinearMap).symm
  simp only [hd,Matrix.det_apply',LinearMap.toMatrix_apply]
  apply ContDiffAt.sum
  intro σ _
  apply contDiffAt_const.mul
  apply contDiffAt_prod
  intro i _
  exact (b.coord (σ i)).toContinuousLinearMap.contDiff.contDiffAt.comp x
    ((contDiffAt_id (𝕜 := ℝ)).clm_apply (contDiffAt_const (c:=b i)))

end P21481
