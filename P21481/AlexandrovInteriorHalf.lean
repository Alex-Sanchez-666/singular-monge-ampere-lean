import P21481.ZeroBoundaryConvex
import P21481.GradientSlope
open MeasureTheory Set Metric
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The Hessian estimate on the inner half-ball at exponent one half. -/
def InteriorHalfEstimate (u : E → ℝ) (C : ℝ) : Prop :=
  (∀ z ∈ ball (0:E) (1/2), ContDiffAt ℝ 2 u z ∧ ‖fderiv ℝ (gradient u) z‖ ≤ C) ∧
  ∀ z ∈ ball (0:E) (1/2), ∀ w ∈ ball (0:E) (1/2),
    ‖fderiv ℝ (gradient u) z - fderiv ℝ (gradient u) w‖ ≤ C * Real.sqrt ‖z-w‖

/-- De Philippis–Figalli, arXiv:1310.6167v1, Theorem 2.19, restricted
to exponent one half. The domain lies between the unit and dimension balls. -/
def AlexandrovInteriorHalf [MeasurableSpace E] (μ : Measure E) : Prop :=
  ∀ a b H : ℝ, 0 < a → 0 < b → 0 < H → ∃ C > (0:ℝ),
    ∀ (D : Set E) (u f : E → ℝ), IsOpen D → ball (0:E) 1 ⊆ D →
      D ⊆ ball (0:E) (Module.finrank ℝ E : ℝ) → ZeroBoundaryConvex D u →
      (∀ z ∈ D, a ≤ f z ∧ f z ≤ b) →
      (∀ z ∈ D, ∀ w ∈ D, |f z - f w| ≤ H * Real.sqrt ‖z-w‖) →
      (∀ A ⊆ D, MeasurableSet A →
        μ (slopeImage D u A) = ∫⁻ z in A, ENNReal.ofReal (f z) ∂μ) →
      InteriorHalfEstimate u C

end P21481
