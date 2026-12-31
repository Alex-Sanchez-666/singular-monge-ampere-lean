import P21481.SecondQuotientPath
import P21481.AngularTraceAE
import Mathlib.Analysis.InnerProductSpace.Trace
open TopologicalSpace Metric Set Filter Topology MeasureTheory
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [FiniteDimensional ℝ E]

theorem SecondExpansion.trace_eq {f : E → ℝ} {x p : E} {A B : E →L[ℝ] E}
    (ha : SecondExpansion f x p A) (hb : SecondExpansion f x p B) :
    LinearMap.trace ℝ E A.toLinearMap = LinearMap.trace ℝ E B.toLinearMap := by
  let e := stdOrthonormalBasis ℝ E
  rw [LinearMap.trace_eq_sum_inner _ e,LinearMap.trace_eq_sum_inner _ e]
  apply Finset.sum_congr rfl
  intro i _
  have he := tendsto_nhds_unique
    (second_quotient_path ha (fun _ => e i) tendsto_const_nhds)
    (second_quotient_path hb (fun _ => e i) tendsto_const_nhds)
  change ⟪e i,A (e i)⟫ = ⟪e i,B (e i)⟫
  rw [real_inner_comm (A (e i)),real_inner_comm (B (e i))]
  linarith

end P21481
