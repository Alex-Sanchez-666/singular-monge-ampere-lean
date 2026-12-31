import P21481.BallJacobian
import P21481.ModelRadialSections
import P21481.GradientSlope
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
open MeasureTheory Set Metric Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem model_gradient {d : ℕ} (hd : 0 < d) (ω : ℝ) {x : E} (hx : x ≠ 0) :
    HasGradientAt (modelRadial d ω)
      (((1/ω)^((d:ℝ)⁻¹) * ‖x‖ ^ ((d:ℝ)⁻¹ - 1)) • x) x := by
  have h := (hasStrictFDerivAt_norm_sq x).hasFDerivAt.sqrt (by positivity : ‖x‖^2 ≠ 0)
  simp only [Real.sqrt_sq (norm_nonneg _)] at h
  unfold HasGradientAt modelRadial
  simp only [div_eq_mul_inv]
  apply (((h.rpow_const (p := 1+(d:ℝ)⁻¹) (.inl (norm_ne_zero_iff.mpr hx))).const_mul
    ((1/ω)^((d:ℝ)⁻¹))).mul_const (1+(d:ℝ)⁻¹)⁻¹).congr_fderiv
  ext1 w
  simp [two_smul, Real.rpow_sub (norm_pos_iff.mpr hx) (d:ℝ)⁻¹ 1]
  field_simp
  ring

end P21481
