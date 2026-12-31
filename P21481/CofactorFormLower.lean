import P21481.DeterminantRankOneDerivative
import P21481.DetLowerOfForm
import P21481.JacobianSmooth
import P21481.RankDet
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
open MeasureTheory Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem cofactor_form_lower {A : E →L[ℝ] E} (hs : A.toLinearMap.IsSymmetric)
    {m B : ℝ} (hm : 0 < m) (hb : 0 < B)
    (hl : ∀ w, m*‖w‖^2 ≤ ⟪A w,w⟫) (hu : ‖A‖ ≤ B) (v : E) :
    (m^Module.finrank ℝ E * m / B^2) * ‖v‖^2 ≤
      fderiv ℝ (fun H : E →L[ℝ] E => H.det) A ((innerSL ℝ v).smulRight v) := by
  have hd := det_lower_of_form hs hm hl
  have hp : 0 < A.det := lt_of_lt_of_le (by positivity) hd
  let T := A.toLinearMap.equivOfDetNeZero hp.ne'
  obtain ⟨y,rfl⟩ := (show Function.Surjective A from T.surjective) v
  rw [determinant_rank_one_derivative]
  have hn := (A.le_opNorm y).trans (mul_le_mul_of_nonneg_right hu (norm_nonneg _))
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hn 2)
    (by positivity : 0 ≤ m^Module.finrank ℝ E * m / B^2)).trans ?_
  rw [mul_pow,← mul_assoc,div_mul_cancel₀ _ (by positivity),mul_assoc]
  exact mul_le_mul hd (hl y) (by positivity) hp.le

end P21481
