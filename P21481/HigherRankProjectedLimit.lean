import P21481.MovingFrameScale
import P21481.HigherRankTestLimit
import P21481.ProjectedScaleTransfer
open MeasureTheory Metric Set Filter Topology
open scoped RealInnerProductSpace ENNReal
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Nontrivial E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [μ.IsAddHaarMeasure]


theorem higher_rank_projected_limit
    (T L D : ℕ → E ≃ₗ[ℝ] E) (Q : E →L[ℝ] E)
    (hD : Tendsto (fun i => (D i).toContinuousLinearEquiv.toContinuousLinearMap) atTop (𝓝 Q))
    (hrank : 2 ≤ Module.finrank ℝ (LinearMap.range Q.toLinearMap))
    {s ε : ℕ → ℝ} (hs : ∀ i, 0 < s i) (he : Tendsto ε atTop (𝓝 0))
    (hDT : ∀ i x, D i (T i x) = s i • x) (ν : ℕ → Measure E)
    (hν : ∀ i (A : Set E), MeasurableSet A →
      ENNReal.ofReal (1-ε i) * singularRadialMeasure μ A ≤ ν i A ∧
      ν i A ≤ ENNReal.ofReal (1+ε i) * singularRadialMeasure μ A)
    {m : ℝ} (hm : 0 < m)
    (hb : Tendsto (fun i => (ENNReal.ofReal (s i) * angularMoment μ (D i:E →ₗ[ℝ] E)).toReal /
      volumeFactor (L i)) atTop (𝓝 m)) :
    let a := m / ((singularRadialMeasure μ).map Q (ball 0 1)).toReal
    0 < a ∧ ∀ (f : E → ℝ≥0∞) (R : ℝ) (M : ℝ≥0∞), M ≠ ∞ →
      Measurable f → (∀ᵐ x ∂singularRadialMeasure μ, ContinuousAt f (Q x)) →
      (∀ x, f x ≤ M) → (∀ x, R < ‖x‖ → f x = 0) →
      Tendsto (fun i => ∫⁻ x, f x ∂((ENNReal.ofReal (volumeFactor (L i)))⁻¹ •
        (ν i).map (T i).symm)) atTop
        (𝓝 (∫⁻ x, f x ∂(ENNReal.ofReal a • (singularRadialMeasure μ).map Q))) := by
  obtain ⟨hp,ht⟩ := moving_frame_scale μ L D Q hD hrank hs hm hb
  refine ⟨hp,?_⟩
  intro f R M hM hf hc hbound hzero
  rw [lintegral_smul_measure,smul_eq_mul]
  apply projected_scale_transfer μ T L D hs he hDT ν hν hp ht f
  exact higher_rank_test_limit μ D Q hD hrank f R M hM hf hc hbound hzero
end P21481
