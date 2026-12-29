import P21481.AxisStretch
import P21481.BallRadial
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.FDeriv.Pow
open Set Metric
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {X : Set E} {H : E → ℝ} {F : E → E}


variable [FiniteDimensional ℝ E]
noncomputable def ballJac (n : ℕ) (y : E) : E →L[ℝ] E :=
  ‖y‖^n • (axisStretch (Submodule.span ℝ {y}) ((n:ℝ)+1)).toContinuousLinearMap

theorem ballJac_det (n : ℕ) {y : E} (hy : y ≠ 0) :
    (ballJac n y).det = (‖y‖^n)^Module.finrank ℝ E * ((n:ℝ)+1) := by
  change LinearMap.det (‖y‖^n • axisStretch (Submodule.span ℝ {y}) ((n:ℝ)+1)) = _
  rw [LinearMap.det_smul,axisStretch_det,finrank_span_singleton hy,pow_one]

theorem ballJac_deriv (n : ℕ) {y : E} (hy : y ≠ 0) :
    HasFDerivAt (ballRank n) (ballJac n y) y := by
  have h := (hasStrictFDerivAt_norm_sq y).hasFDerivAt.sqrt (by positivity : ‖y‖^2 ≠ 0)
  simp only [Real.sqrt_sq (norm_nonneg _)] at h
  apply ((h.pow n).smul (hasFDerivAt_id y)).congr_fderiv
  ext1 w
  simp [ballJac,axisStretch,Submodule.starProjection_singleton,smul_add,smul_smul,two_smul]
  congr 1
  cases n with
  | zero => simp
  | succ k =>
    rw [Nat.succ_sub_one,pow_succ]
    field_simp
    ring
end P21481
