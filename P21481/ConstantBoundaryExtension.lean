import P21481.OrderedExhaustionLimit
import Mathlib.Topology.Piecewise
open MeasureTheory Set Metric Filter Topology
open scoped ENNReal Pointwise RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
open TopologicalSpace


omit [FiniteDimensional ℝ E] [InnerProductSpace ℝ E] in
theorem constant_boundary_extension {D : Set E} {f : E → ℝ} {H : ℝ}
    (hf : ContinuousOn f (closure D)) (hn : ∀ x ∈ D, 0 ≤ f x)
    (hh : 0 ≤ H) (hb : ∀ x ∈ frontier D, f x = H) :
    ∃ F : E → ℝ, Continuous F ∧ (∀ x, 0 ≤ F x) ∧ EqOn F f D ∧
      ∀ x ∉ D, F x = H := by
  classical
  refine ⟨D.piecewise f (fun _ => H),continuous_piecewise hb hf continuousOn_const,?_,?_,?_⟩
  · intro x
    by_cases hx : x ∈ D
    · simpa [hx] using hn x hx
    simpa [hx] using hh
  · intro x hx
    simp [hx]
  intro x hx
  simp [hx]

end P21481
