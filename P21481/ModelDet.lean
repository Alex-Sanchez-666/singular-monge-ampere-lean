import P21481.BallJacobian
import P21481.ModelRadialSections
import P21481.GradientSlope
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
open MeasureTheory Set Metric Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem model_det {d : ℕ} (hd : 0 < d) (he : Module.finrank ℝ E = d)
    {ω : ℝ} (hω : 0 < ω) {x : E} (hx : x ≠ 0) :
    ((((1/ω)^((d:ℝ)⁻¹) * ‖x‖ ^ ((d:ℝ)⁻¹ - 1)) •
      (axisStretch (Submodule.span ℝ {x}) ((d:ℝ)⁻¹)).toContinuousLinearMap) : E →L[ℝ] E).det =
      ((d:ℝ)*ω)⁻¹ * ‖x‖ ^ (1-(d:ℝ)) := by
  change LinearMap.det (((1/ω)^((d:ℝ)⁻¹) * ‖x‖ ^ ((d:ℝ)⁻¹ - 1)) •
    axisStretch (Submodule.span ℝ {x}) ((d:ℝ)⁻¹)) = _
  rw [LinearMap.det_smul,axisStretch_det,finrank_span_singleton hx,pow_one,he,mul_pow,
    Real.rpow_inv_natCast_pow (by positivity) hd.ne',← Real.rpow_mul_natCast (norm_nonneg _),
    sub_mul,inv_mul_cancel₀ (by positivity : (d:ℝ) ≠ 0),one_mul]
  field_simp

end P21481
