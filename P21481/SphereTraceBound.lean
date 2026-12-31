import P21481.IntegralSpinGap
import P21481.SphereTrace
import P21481.AngularTraceAE
import Mathlib.Analysis.InnerProductSpace.Trace
open TopologicalSpace Metric Set Filter Topology MeasureTheory
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable {k : ℕ} (b : OrthonormalBasis (Fin k) ℝ E)

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem sphereTrace_bound (μ : Measure E) [μ.IsAddHaarMeasure] (K : NonemptyCompacts E) :
    ∫⁻ θ : sphere (0:E) 1, sphereTrace b K θ ∂μ.toSphere ≤
      ENNReal.ofReal (((k:ℝ)-1) * ∫ θ : sphere (0:E) 1, bodyGain K θ 0 ∂μ.toSphere) := by
  let u := fun n : ℕ => (1:ℝ) / (n+1:ℝ)
  let g := fun n (θ : sphere (0:E) 1) => spinGap b (fun z => bodyGain K z 0) (u n) θ
  have hc (n : ℕ) : Continuous (g n) :=
    (spinGap_continuous b K (u n)).comp continuous_subtype_val
  have hm (n : ℕ) : Measurable (fun θ => ENNReal.ofReal (g n θ)) :=
    (hc n).measurable.ennreal_ofReal
  have hi (n : ℕ) : Integrable (g n) μ.toSphere := by
    rw [← integrableOn_univ]
    exact (hc n).continuousOn.integrableOn_compact isCompact_univ
  have he (n : ℕ) : ∫⁻ θ, ENNReal.ofReal (g n θ) ∂μ.toSphere =
      ENNReal.ofReal (((k:ℝ)-1) * ∫ θ : sphere (0:E) 1, bodyGain K θ 0 ∂μ.toSphere) := by
    rw [← ofReal_integral_eq_lintegral_ofReal (hi n)
      (Eventually.of_forall fun θ => spinGap_nonneg b K (u n) θ)]
    exact congrArg ENNReal.ofReal (integral_spinGap b μ K (t := u n) (by unfold u; positivity))
  refine (lintegral_liminf_le (μ := μ.toSphere) (u := atTop) hm).trans ?_
  simp_rw [he]
  rw [liminf_const]

end P21481
