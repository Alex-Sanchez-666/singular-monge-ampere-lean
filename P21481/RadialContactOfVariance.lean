import P21481.IntegralSpherePositive
import P21481.AngularVarianceComparison
import P21481.TangentConstZero
import P21481.IntegralSupportTrace
import P21481.AngularTraceAE
import Mathlib.Analysis.InnerProductSpace.Trace
open TopologicalSpace Metric Set Filter Topology MeasureTheory
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]

/-- Conditional equality case of (angular). The variance lower bound
is still required, with any center for which it holds. -/
theorem radial_contact_of_variance (μ : Measure E) [μ.IsAddHaarMeasure]
    (alex : AlexandrovExpansion μ) (K : NonemptyCompacts E)
    {d : ℕ} (hd : 1 < d) (hk : Module.finrank ℝ E ≤ d)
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
      Module.finrank ℝ E = d ∧ m = 0 ∧
        ∀ᵐ θ : sphere (0:E) 1 ∂μ.toSphere, gradient h θ = h θ • (θ:E) := by
  intro h m hv hl
  obtain ⟨T,ht,hn,hi,ha,hu⟩ := integral_support_trace μ alex K
  have hc : Continuous h := bodyGain_rank_continuous K 0
  have he : ∀ᵐ θ : sphere (0:E) 1 ∂μ.toSphere,
      0 < h θ ∧ ⟪(θ:E),gradient h θ⟫ = h θ := by
    filter_upwards [hp,support_hessian_sphere μ alex K] with θ hθ hs
    obtain ⟨_,_,_,_,_,hy⟩ := hs
    exact ⟨hθ,hy⟩
  obtain ⟨hdim,hm⟩ := angular_variance_comparison μ hd hk h (gradient h) m hc
    (integral_sphere_positive μ hc hp) he hv ((hl T ht hn hi ha).trans hu)
  have hz : m = 0 := by
    apply tangent_const_zero μ
    filter_upwards [hm,he] with θ ht hy
    rw [← ht,inner_sub_right,hy.2,real_inner_smul_right,real_inner_self_eq_norm_sq]
    simp
  refine ⟨hdim,hz,?_⟩
  filter_upwards [hm] with θ ht
  exact sub_eq_zero.mp (ht.trans hz)

end P21481
