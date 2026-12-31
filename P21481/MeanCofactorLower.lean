import P21481.MeanDifferentialLower
import P21481.SegmentEllipticity
import P21481.CofactorFormLower
import P21481.MeanDifferential
import P21481.JacobianSmooth
import P21481.RankDet
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
open MeasureTheory Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem mean_cofactor_lower {A B : E →L[ℝ] E} {m R : ℝ} (hm : 0 < m) (hr : 0 < R)
    (ha : A.toLinearMap.IsSymmetric) (hb : B.toLinearMap.IsSymmetric)
    (h1 : ∀ w, m*‖w‖^2 ≤ ⟪A w,w⟫) (h2 : ∀ w, m*‖w‖^2 ≤ ⟪B w,w⟫)
    (hA : ‖A‖ ≤ R) (hB : ‖B‖ ≤ R) (v : E) :
    (m^Module.finrank ℝ E * m / R^2) * ‖v‖^2 ≤
      meanDifferential (fun H : E →L[ℝ] E => H.det) A B ((innerSL ℝ v).smulRight v) := by
  let F := fun H : E →L[ℝ] E => H.det
  let G := fun t : ℝ => fderiv ℝ F (A + t • (B-A))
  let V := (innerSL ℝ v).smulRight v
  let c := (m^Module.finrank ℝ E * m / R^2) * ‖v‖^2
  have h (t : ℝ) (ht : t ∈ Ioc (0:ℝ) 1) : c ≤ G t V := by
    obtain ⟨hs,hl⟩ := segment_ellipticity ht ha hb h1 h2
    exact cofactor_form_lower hs hm hr hl (segment_norm_bound ht hA hB) v
  exact mean_differential_lower (F := F) (determinant_smooth.of_le (by simp)) A B V c h

end P21481
