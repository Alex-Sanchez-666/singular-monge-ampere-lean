import P21481.TwoPoleTestLimit
import P21481.TwoPoleLaw
import P21481.UnitLimitTransfer
import P21481.UnitPoleConcentration
open MeasureTheory Metric Set Filter Topology
open scoped RealInnerProductSpace ENNReal
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Nontrivial E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [μ.IsAddHaarMeasure]


theorem rank_one_projected_limit (hd : 1 < Module.finrank ℝ E)
    (T L D : ℕ → E ≃ₗ[ℝ] E) (Q : E →L[ℝ] E)
    (hD : Tendsto (fun i => (D i).toContinuousLinearEquiv.toContinuousLinearMap) atTop (𝓝 Q))
    (hrank : Module.finrank ℝ (LinearMap.range Q.toLinearMap) = 1)
    {s ε : ℕ → ℝ} (hs : ∀ i, 0 < s i) (he : Tendsto ε atTop (𝓝 0))
    (hDT : ∀ i x, D i (T i x) = s i • x) (ν : ℕ → Measure E)
    (hν : ∀ i (A : Set E), MeasurableSet A →
      ENNReal.ofReal (1-ε i) * singularRadialMeasure μ A ≤ ν i A ∧
      ν i A ≤ ENNReal.ofReal (1+ε i) * singularRadialMeasure μ A)
    {m : ℝ} (hm : 0 < m)
    (hb : Tendsto (fun i => (ENNReal.ofReal (s i) * angularMoment μ (D i:E →ₗ[ℝ] E)).toReal /
      volumeFactor (L i)) atTop (𝓝 m)) :
    ∃ e : E, ‖e‖ = 1 ∧ (∀ x, ⟪e,Q x⟫ • e = Q x) ∧
      ∀ f : E → ℝ, Continuous f → HasCompactSupport f → (∀ x, 0 ≤ f x) →
      Tendsto (fun i => ∫⁻ x, ENNReal.ofReal (f x) ∂((ENNReal.ofReal (volumeFactor (L i)))⁻¹ •
        (ν i).map (T i).symm)) atTop
        (𝓝 (∫⁻ x, ENNReal.ofReal (f x) ∂(ENNReal.ofReal m • twoPoleLaw e))) := by
  obtain ⟨e,hu,hq,ht⟩ := unit_pole_concentration μ hd D Q hD hrank
  refine ⟨e,hu,hq,?_⟩
  intro f hf hc hn
  obtain ⟨R,hR,hr⟩ := hc.isCompact.isBounded.subset_ball_lt 0 (0:E)
  have hz (x : E) (hx : R ≤ ‖x‖) : f x = 0 := by
    by_contra h
    have hs : x ∈ Function.support f := h
    exact hx.not_gt (mem_ball_zero_iff.mp (hr (subset_closure hs)))
  rw [lintegral_smul_measure,smul_eq_mul,two_pole_integral e hf hn]
  exact unit_limit_transfer μ T L D hs he hDT ν hν hm hb (fun x => ENNReal.ofReal (f x))
    (two_pole_test_limit μ D hu ht hf hn hR hz)
end P21481
