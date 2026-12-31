import P21481.WeightedVarianceBound
import P21481.ClipCenter
import P21481.PositionFatou
open TopologicalSpace Metric Set Filter Topology MeasureTheory
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [FiniteDimensional ℝ E]

theorem inverse_trace_limit {J L : E →ₗ[ℝ] E} {ι : Type*} {l : Filter ι}
    {A T : ι → E →ₗ[ℝ] E}
    (hj : ∀ v, Tendsto (fun i => LinearMap.adjoint (A i) v) l (𝓝 (LinearMap.adjoint J v)))
    (ht : ∀ (v : ι → E) (w : E), Tendsto v l (𝓝 w) →
      Tendsto (fun i => T i (v i)) l (𝓝 (L w))) :
    Tendsto (fun i => LinearMap.trace ℝ E ((A i).comp ((T i).comp (LinearMap.adjoint (A i)))))
      l (𝓝 (LinearMap.trace ℝ E (J.comp (L.comp (LinearMap.adjoint J))))) := by
  let e := stdOrthonormalBasis ℝ E
  simp only [LinearMap.trace_eq_sum_inner _ e,LinearMap.comp_apply]
  apply tendsto_finsetSum
  intro k _
  simp_rw [← LinearMap.adjoint_inner_left (A _),← LinearMap.adjoint_inner_left J]
  exact (hj (e k)).inner (ht _ _ (hj (e k)))

end P21481
