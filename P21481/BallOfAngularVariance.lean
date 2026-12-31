import P21481.BallOfRadialContacts
import P21481.AngularTraceAE
import Mathlib.Analysis.InnerProductSpace.Trace
open TopologicalSpace Metric Set Filter Topology MeasureTheory
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]

/-- Conditional reduction. The lower bound in (angular) is an explicit premise. -/
theorem ball_of_angular_variance (μ : Measure E) [μ.IsAddHaarMeasure]
    (alex : AlexandrovExpansion μ) (K : NonemptyCompacts E)
    (hc : Convex ℝ (K:Set E)) {d : ℕ} (hd : 1 < d) (hk : Module.finrank ℝ E ≤ d)
    (hp : ∀ᵐ θ : sphere (0:E) 1 ∂μ.toSphere, 0 < bodyGain K θ 0) :
    let h := fun x => bodyGain K x 0
    ∀ m : E,
      Integrable (fun θ : sphere (0:E) 1 => ‖gradient h θ - m‖^2 / h θ) μ.toSphere →
      (∀ T : E → ℝ, Measurable T → (∀ x, 0 ≤ T x) →
        Integrable (fun θ : sphere (0:E) 1 => T θ) μ.toSphere →
        (∀ᵐ θ : sphere (0:E) 1 ∂μ.toSphere,
          ∃ H : E →L[ℝ] E, SecondExpansion h (θ:E) (gradient h θ) H ∧
            T θ = LinearMap.trace ℝ E H.toLinearMap) →
        ((d:ℝ)-1) * (∫ θ : sphere (0:E) 1, ‖gradient h θ - m‖^2 / h θ ∂μ.toSphere) ≤
          ∫ θ : sphere (0:E) 1, T θ ∂μ.toSphere) →
      Module.finrank ℝ E = d ∧ ∃ r : ℝ, 0 < r ∧ (K:Set E) = closedBall 0 r := by
  intro h m hv hl
  obtain ⟨he,_,ha⟩ := radial_contact_of_variance μ alex K hd hk hp m hv hl
  refine ⟨he,ball_of_radial_contacts μ K hc (by omega) hp ?_⟩
  filter_upwards [ha,support_hessian_sphere μ alex K] with θ ht hs
  obtain ⟨_,_,_,_,hm,_⟩ := hs
  rw [ht] at hm
  exact hm

end P21481
