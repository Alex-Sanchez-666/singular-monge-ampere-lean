import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import P21481.AngularTraceAE
import Mathlib.Analysis.InnerProductSpace.Trace
open TopologicalSpace Metric Set Filter Topology MeasureTheory
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]


theorem radial_quotient_deriv {h : E → ℝ} {x : E} (hx : x ≠ 0)
    (hd : HasFDerivAt h (innerSL ℝ ((h x / ‖x‖) • polarUnit x)) x) :
    HasFDerivAt (fun z => h z / ‖z‖) (0 : E →L[ℝ] ℝ) x := by
  have hp := norm_pos_iff.mpr hx
  have hn := (hasStrictFDerivAt_norm_sq x).hasFDerivAt.sqrt (by positivity)
  simp only [Real.sqrt_sq (norm_nonneg _)] at hn
  have hi := (hasDerivAt_inv hp.ne').comp_hasFDerivAt x hn
  have he := hd.mul hi
  simp only [div_eq_mul_inv]
  convert! he using 1
  ext v
  simp [polarUnit]
  field_simp
  ring

end P21481
