import P21481.BallJacobian
import P21481.ModelRadialSections
import P21481.GradientSlope
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
open MeasureTheory Set Metric Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem radial_field_derivative (K p : ℝ) {x : E} (hx : x ≠ 0) :
    HasFDerivAt (fun y : E => (K * ‖y‖ ^ (p-1)) • y)
      ((K * ‖x‖ ^ (p-1)) • (axisStretch (Submodule.span ℝ {x}) p).toContinuousLinearMap) x := by
  have h := (hasStrictFDerivAt_norm_sq x).hasFDerivAt.sqrt (by positivity : ‖x‖^2 ≠ 0)
  simp only [Real.sqrt_sq (norm_nonneg _)] at h
  apply (((h.rpow_const (p := p-1) (.inl (norm_ne_zero_iff.mpr hx))).const_mul K).smul
    (hasFDerivAt_id x)).congr_fderiv
  ext1 w
  simp [axisStretch,Submodule.starProjection_singleton,smul_add,smul_smul,two_smul]
  congr 1
  rw [Real.rpow_sub (norm_pos_iff.mpr hx) (p-1) 1,Real.rpow_one]
  field_simp
  ring

end P21481
