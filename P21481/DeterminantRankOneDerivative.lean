import P21481.DeterminantSmooth
import P21481.RankOneDetLine
import P21481.JacobianSmooth
import P21481.RankDet
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
open MeasureTheory Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem determinant_rank_one_derivative (A : E →L[ℝ] E) (y : E) :
    fderiv ℝ (fun H : E →L[ℝ] E => H.det) A ((innerSL ℝ (A y)).smulRight (A y)) =
      A.det * ⟪A y,y⟫ := by
  let R := (innerSL ℝ (A y)).smulRight (A y)
  let F := fun H : E →L[ℝ] E => H.det
  have h : DifferentiableAt ℝ F A :=
    determinant_smooth.differentiable (by simp) A
  have hp : HasDerivAt (fun s : ℝ => A + s • R) R 0 := by
    simpa only [one_smul] using (((hasDerivAt_id' (0:ℝ)).smul_const R).const_add A)
  have hd := h.hasFDerivAt.comp_hasDerivAt_of_eq 0 hp (by simp)
  have he : (fun s : ℝ => F (A + s • R)) =
      fun s => A.det * (1 + s * ⟪A y,y⟫) := funext (rank_one_det_line A y)
  have h' : HasDerivAt (fun s : ℝ => F (A + s • R)) (A.det * ⟪A y,y⟫) 0 := by
    rw [he]
    simpa only [one_mul] using ((((hasDerivAt_id' (0:ℝ)).mul_const ⟪A y,y⟫).const_add 1).const_mul A.det)
  exact hd.unique h'

end P21481
