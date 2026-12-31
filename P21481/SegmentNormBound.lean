import P21481.JacobianSmooth
import P21481.RankDet
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
open MeasureTheory Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff
namespace P21481
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem segment_norm_bound {A B : X} {R t : ℝ} (ht : t ∈ Ioc (0:ℝ) 1)
    (ha : ‖A‖ ≤ R) (hb : ‖B‖ ≤ R) : ‖A + t • (B-A)‖ ≤ R := by
  rw [show A + t • (B-A) = (1-t) • A + t • B by rw [sub_smul,one_smul,smul_sub]; abel]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul,Real.norm_of_nonneg (sub_nonneg.mpr ht.2),
    Real.norm_of_nonneg ht.1.le]
  nlinarith [mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr ht.2),
    mul_le_mul_of_nonneg_left hb ht.1.le]

theorem segment_difference_bound {A B C D : X} {R t : ℝ} (ht : t ∈ Ioc (0:ℝ) 1)
    (ha : ‖A-C‖ ≤ R) (hb : ‖B-D‖ ≤ R) :
    ‖(A + t • (B-A)) - (C + t • (D-C))‖ ≤ R := by
  rw [show (A + t • (B-A)) - (C + t • (D-C)) =
    A-C + t • ((B-D)-(A-C)) by simp only [smul_sub]; abel]
  exact segment_norm_bound ht ha hb

end P21481
