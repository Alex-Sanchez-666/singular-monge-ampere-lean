import P21481.EllipticAnnularReplacement
import P21481.DeterminantLinearization
open MeasureTheory Metric Set Filter Topology
open scoped RealInnerProductSpace ENNReal ContDiff
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Homogeneous interior Schauder estimate on balls (Gilbarg–Trudinger,
Chapter 6). The coefficients act linearly on Hessians, with ellipticity
tested on positive rank-one operators. -/
def InteriorSchauderHalf (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] : Prop :=
  ∀ a K N : ℝ, 0 < a → 0 < K → 0 < N → ∃ C > (0:ℝ),
    ∀ (x : E) (s : ℝ), 0 < s → ∀ (u : E → ℝ) (L : E → (E →L[ℝ] E) →L[ℝ] ℝ),
    ∀ J ≥ (0:ℝ),
    (∀ y ∈ ball x s, ContDiffAt ℝ 2 u y ∧ |u y| ≤ J ∧
      L y (fderiv ℝ (gradient u) y) = 0 ∧ ‖L y‖ ≤ K ∧
      (∀ v, a*‖v‖^2 ≤ L y ((innerSL ℝ v).smulRight v)) ∧
      ∀ z ∈ ball x s, ‖L y - L z‖ ≤ N * Real.sqrt (‖y-z‖/s)) →
    ∀ y ∈ ball x (s/2), |u y| + s*‖gradient u y‖ + s^2*‖fderiv ℝ (gradient u) y‖ ≤ C*J

end P21481
