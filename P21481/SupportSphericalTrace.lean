import P21481.SphereTraceEq
import P21481.SphereTraceBound
import P21481.AngularTraceAE
import Mathlib.Analysis.InnerProductSpace.Trace
open TopologicalSpace Metric Set Filter Topology MeasureTheory
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]

/-- The right-hand inequality in (angular), including dimension one.
The chosen density is measurable on the ambient space for use in the joint law. -/
theorem support_spherical_trace (μ : Measure E) [μ.IsAddHaarMeasure]
    (alex : AlexandrovExpansion μ) (K : NonemptyCompacts E) :
    let h := fun x => bodyGain K x 0
    ∃ T : E → ℝ≥0∞, Measurable T ∧
      (∀ᵐ θ : sphere (0:E) 1 ∂μ.toSphere,
        ∃ H : E →L[ℝ] E, SecondExpansion h (θ:E) (gradient h θ) H ∧
          T θ = ENNReal.ofReal (LinearMap.trace ℝ E H.toLinearMap) ∧
          0 ≤ LinearMap.trace ℝ E H.toLinearMap) ∧
      ∫⁻ θ : sphere (0:E) 1, T θ ∂μ.toSphere ≤
        ENNReal.ofReal (((Module.finrank ℝ E:ℝ)-1) *
          ∫ θ : sphere (0:E) 1, h θ ∂μ.toSphere) := by
  intro h
  let b := stdOrthonormalBasis ℝ E
  refine ⟨sphereTrace b K,sphereTrace_measurable b K,?_,sphereTrace_bound b μ K⟩
  filter_upwards [support_hessian_sphere μ alex K] with θ hθ
  obtain ⟨H,ha,hz,hn,_,hp⟩ := hθ
  refine ⟨H,ha,sphereTrace_eq b K ha hp (by simp) hz,?_⟩
  rw [LinearMap.trace_eq_sum_inner H.toLinearMap b]
  refine Finset.sum_nonneg fun i _ => ?_
  rw [real_inner_comm]
  exact hn (b i)

end P21481
