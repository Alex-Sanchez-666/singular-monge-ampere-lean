import P21481.FiniteRankTransport
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
open MeasureTheory Metric Set Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

/-- Coupled finite targets converging everywhere, with a common pointwise
norm bound. No integrability of that bound is required. -/
theorem rank_transport_approximation (μ : Measure E) [μ.IsAddHaarMeasure]
    (P : Measure E) [IsProbabilityMeasure P] :
    ∃ (q : ℕ → E → E) (u : ℕ → E → ℝ),
      (∀ n, Measurable (q n) ∧ (range (q n)).Finite ∧
        ConvexOn ℝ univ (u n) ∧ u n 0 = 0 ∧
        (rankLaw μ).map (gradient (u n)) = P.map (q n)) ∧
      (∀ y, Tendsto (fun n => q n y) atTop (𝓝 y)) ∧
      ∀ y n, ‖q n y‖ ≤ ‖y‖ + ‖y‖ := by
  let q := SimpleFunc.approxOn (id : E → E) measurable_id univ 0 (mem_univ _)
  choose u hu using fun n => finite_range_transport μ P (q n) (q n).measurable (q n).finite_range
  refine ⟨fun n => q n,u,fun n => ⟨(q n).measurable,(q n).finite_range,hu n⟩,?_,?_⟩
  · intro y
    exact SimpleFunc.tendsto_approxOn (f := (id : E → E)) measurable_id (mem_univ 0)
      (x := y) (by simp)
  intro y n
  exact SimpleFunc.norm_approxOn_zero_le (f := (id : E → E)) measurable_id (mem_univ _) y n

end P21481
