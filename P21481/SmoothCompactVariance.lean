import P21481.VariancePotentialLimit
import P21481.WeightedVarianceOfRegularized
import P21481.MollifiedPotential
import P21481.MeasurableShiftedEnergy
import P21481.BoundedVarianceLimit
import P21481.SmoothAverage
import P21481.UnitMollifier
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import P21481.HessianKernelLimit
open TopologicalSpace Metric Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]


open scoped ENNReal

noncomputable def compactWeight (U V : E → ℝ) (δ : ℝ) (x : E) :=
  Real.exp (-U x - (V x + δ * ‖x‖^2 / 2))

omit [FiniteDimensional ℝ E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem compactWeight_mul (U V : E → ℝ) (δ : ℝ) (x : E) (b : ℝ≥0∞) :
    ENNReal.ofReal (compactWeight U V δ x) * b =
      ENNReal.ofReal (Real.exp (-U x)) *
        (ENNReal.ofReal (Real.exp (-(V x + δ * ‖x‖^2 / 2))) * b) := by
  rw [compactWeight,sub_eq_add_neg,Real.exp_add,ENNReal.ofReal_mul (Real.exp_pos _).le,mul_assoc]

/-- Remaining estimate for smooth potentials on a compact body. The test
is globally Lipschitz and the energy retains only the Hessian of V plus δI. -/
def SmoothCompactVariance (μ : Measure E) : Prop :=
  ∀ (A : Set E) (U V : E → ℝ) (Z : E → E) (δ : ℝ), 0 < δ →
    IsCompact A → Convex ℝ A → (interior A).Nonempty →
    ConvexOn ℝ univ U → ConvexOn ℝ univ V →
    ContDiff ℝ (⊤ : ENat) U → ContDiff ℝ (⊤ : ENat) V →
    (∃ K, LipschitzWith K U) → (∃ K, LipschitzWith K V) → (∃ K, LipschitzWith K Z) →
    ∃ a : E, (∫⁻ x in A, ENNReal.ofReal (compactWeight U V δ x) *
      ENNReal.ofReal (‖Z x - a‖^2) ∂μ) ≤
      ∫⁻ x in A, jacobianEnergy (compactWeight U V δ x) (fderiv ℝ Z x).toLinearMap
        (shiftedInverse (fderiv ℝ (gradient V) x).toLinearMap δ) ∂μ

end P21481
