import P21481.SegmentNormBound
import P21481.JacobianSmooth
import P21481.RankDet
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
open MeasureTheory Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem segment_ellipticity {A B : E →L[ℝ] E} {m t : ℝ} (ht : t ∈ Ioc (0:ℝ) 1)
    (ha : A.toLinearMap.IsSymmetric) (hb : B.toLinearMap.IsSymmetric)
    (h1 : ∀ w, m*‖w‖^2 ≤ ⟪A w,w⟫) (h2 : ∀ w, m*‖w‖^2 ≤ ⟪B w,w⟫) :
    let H := A + t • (B-A)
    H.toLinearMap.IsSymmetric ∧ ∀ w, m*‖w‖^2 ≤ ⟪H w,w⟫ := by
  intro H
  have he (v w : E) : ⟪H v,w⟫ = ⟪A v,w⟫ + t*(⟪B v,w⟫-⟪A v,w⟫) := by
    simp [H,inner_add_left,inner_sub_left,real_inner_smul_left]
  constructor
  · intro v w
    change ⟪H v,w⟫ = ⟪v,H w⟫
    rw [real_inner_comm (H w) v,he,he]
    have hA : ⟪A v,w⟫ = ⟪A w,v⟫ := (ha v w).trans (real_inner_comm _ _)
    have hB : ⟪B v,w⟫ = ⟪B w,v⟫ := (hb v w).trans (real_inner_comm _ _)
    rw [hA,hB]
  intro w
  rw [he]
  linarith [mul_le_mul_of_nonneg_left (h1 w) (sub_nonneg.mpr ht.2),
    mul_le_mul_of_nonneg_left (h2 w) ht.1.le]

end P21481
