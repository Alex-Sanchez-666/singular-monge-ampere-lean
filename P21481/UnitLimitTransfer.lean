import P21481.UnitTestWeight
import P21481.ProjectedScaleTransfer
open MeasureTheory Metric Set Filter Topology
open scoped RealInnerProductSpace ENNReal
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Nontrivial E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [μ.IsAddHaarMeasure]


theorem unit_limit_transfer (T L D : ℕ → E ≃ₗ[ℝ] E)
    {s ε : ℕ → ℝ} (hs : ∀ i, 0 < s i) (he : Tendsto ε atTop (𝓝 0))
    (hDT : ∀ i x, D i (T i x) = s i • x) (ν : ℕ → Measure E)
    (hν : ∀ i (A : Set E), MeasurableSet A →
      ENNReal.ofReal (1-ε i) * singularRadialMeasure μ A ≤ ν i A ∧
      ν i A ≤ ENNReal.ofReal (1+ε i) * singularRadialMeasure μ A)
    {m : ℝ} (hm : 0 < m)
    (hb : Tendsto (fun i => (ENNReal.ofReal (s i) * angularMoment μ (D i:E →ₗ[ℝ] E)).toReal /
      volumeFactor (L i)) atTop (𝓝 m))

    (g : E → ℝ≥0∞) {b : ℝ≥0∞}
    (hg : Tendsto (fun i => ∫⁻ x, g x ∂unitProjection μ (D i)) atTop (𝓝 b)) :
    Tendsto (fun i => ∫⁻ x, g x ∂((ENNReal.ofReal (volumeFactor (L i)))⁻¹ •
      (ν i).map (T i).symm)) atTop (𝓝 (ENNReal.ofReal m * b)) := by
  refine projected_test_squeeze _ (fun i => ENNReal.ofReal (s i / volumeFactor (L i)) •
    (singularRadialMeasure μ).map (D i)) he
    (fun i => projected_sandwich μ (T i) (L i) (D i) (hs i) (hDT i) (ν i) (hν i)) g ?_
  simp_rw [unit_test_weight]
  exact ENNReal.Tendsto.mul (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hb)
    (Or.inl (ENNReal.ofReal_pos.mpr hm).ne') hg (Or.inr ENNReal.ofReal_ne_top)
end P21481
