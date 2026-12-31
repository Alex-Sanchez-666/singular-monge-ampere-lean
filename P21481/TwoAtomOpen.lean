import P21481.TwoPoleLaw
import P21481.AxisStretch
import P21481.ScaleMeasure
open MeasureTheory Measure Metric Set Filter Topology
open scoped RealInnerProductSpace ENNReal InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem two_atom_open {e : E} {c : ℝ≥0∞} (hc : 0 < c) {U : Set E} (ho : IsOpen U) :
    0 < (c • (Measure.dirac e + Measure.dirac (-e))) U ↔ (U ∩ {e,-e}).Nonempty := by
  rw [Measure.smul_apply,smul_eq_mul,Measure.add_apply,Measure.dirac_apply' _ ho.measurableSet,
    Measure.dirac_apply' _ ho.measurableSet]
  have h : (U ∩ {e,-e}).Nonempty ↔ e ∈ U ∨ -e ∈ U := by
    simp [Set.Nonempty,and_or_left,exists_or]
  rw [h]
  by_cases h₁ : e ∈ U <;> by_cases h₂ : -e ∈ U <;> simp [h₁,h₂,hc, mul_add]
end P21481
