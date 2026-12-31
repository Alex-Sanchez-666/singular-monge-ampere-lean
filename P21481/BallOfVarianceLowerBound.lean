import P21481.AngularVarianceIntegrable
import P21481.BallOfAngularVariance
import P21481.AngularTraceAE
import Mathlib.Analysis.InnerProductSpace.Trace
open TopologicalSpace Metric Set Filter Topology MeasureTheory
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]

theorem ball_of_variance_lower_bound (μ : Measure E) [μ.IsAddHaarMeasure]
    (alex : AlexandrovExpansion μ) (K : NonemptyCompacts E)
    (hc : Convex ℝ (K:Set E)) {d : ℕ} (hd : 1 < d) (hk : Module.finrank ℝ E ≤ d)
    (hp : ∀ᵐ θ : sphere (0:E) 1 ∂μ.toSphere, 0 < bodyGain K θ 0)
    (hf : (∫⁻ θ, ENNReal.ofReal ((bodyGain K (θ:E) 0)⁻¹) ∂μ.toSphere) ≠ ∞) :
    let h := fun x => bodyGain K x 0
    ∀ m : E,
      (∀ T : E → ℝ, Measurable T → (∀ x, 0 ≤ T x) →
        Integrable (fun θ : sphere (0:E) 1 => T θ) μ.toSphere →
        (∀ᵐ θ : sphere (0:E) 1 ∂μ.toSphere,
          ∃ H : E →L[ℝ] E, SecondExpansion h (θ:E) (gradient h θ) H ∧
            T θ = LinearMap.trace ℝ E H.toLinearMap) →
        ((d:ℝ)-1) * (∫ θ : sphere (0:E) 1, ‖gradient h θ - m‖^2 / h θ ∂μ.toSphere) ≤
          ∫ θ : sphere (0:E) 1, T θ ∂μ.toSphere) →
      Module.finrank ℝ E = d ∧ ∃ r : ℝ, 0 < r ∧ (K:Set E) = closedBall 0 r := by
  intro h m hl
  exact ball_of_angular_variance μ alex K hc hd hk hp m
    (angular_variance_integrable μ alex K m hp hf) hl

end P21481
