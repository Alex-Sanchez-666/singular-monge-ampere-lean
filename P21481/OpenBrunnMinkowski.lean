import P21481.ProjectedWeight
import P21481.ProjectedSublevel
import Mathlib.MeasureTheory.Measure.Haar.Unique
import P21481.GapMassBound
import P21481.NormalizedFunctionalLimit
import P21481.VolumeFactor
open TopologicalSpace MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

open MeasureTheory.Measure
variable {V F : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]


/-- Classical Brunn–Minkowski in containment form for open sets of finite measure.
The containing set need not itself be a Minkowski sum. -/
def OpenBrunnMinkowski (κ : Measure F) : Prop :=
  0 < Module.finrank ℝ F →
  ∀ U V S : Set F, IsOpen U → IsOpen V → IsOpen S →
    U.Nonempty → V.Nonempty → κ U ≠ ∞ → κ V ≠ ∞ → κ S ≠ ∞ →
    ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
    (∀ x ∈ U, ∀ y ∈ V, a • x + b • y ∈ S) →
    a * (κ U).toReal ^ (Module.finrank ℝ F : ℝ)⁻¹ +
    b * (κ V).toReal ^ (Module.finrank ℝ F : ℝ)⁻¹ ≤
      (κ S).toReal ^ (Module.finrank ℝ F : ℝ)⁻¹

theorem scale_root_inequality (c x y z : ℝ≥0∞) (a b p : ℝ)
    (h : a * x.toReal ^ p + b * y.toReal ^ p ≤ z.toReal ^ p) :
    a * (c*x).toReal ^ p + b * (c*y).toReal ^ p ≤ (c*z).toReal ^ p := by
  simp only [ENNReal.toReal_mul,Real.mul_rpow ENNReal.toReal_nonneg ENNReal.toReal_nonneg]
  have ht := mul_le_mul_of_nonneg_left h (Real.rpow_nonneg c.toReal_nonneg p)
  linarith

end P21481
