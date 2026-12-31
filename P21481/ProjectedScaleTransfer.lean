import P21481.ProjectedTestSqueeze
import P21481.ProjectedSandwich
open MeasureTheory Metric Set Filter Topology
open scoped RealInnerProductSpace ENNReal
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Nontrivial E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [μ.IsAddHaarMeasure]


omit [Nontrivial E] in
theorem projected_scale_transfer (T L D : ℕ → E ≃ₗ[ℝ] E)
    {s ε : ℕ → ℝ} (hs : ∀ i, 0 < s i) (he : Tendsto ε atTop (𝓝 0))
    (hDT : ∀ i x, D i (T i x) = s i • x) (ν : ℕ → Measure E)
    (hν : ∀ i (A : Set E), MeasurableSet A →
      ENNReal.ofReal (1-ε i) * singularRadialMeasure μ A ≤ ν i A ∧
      ν i A ≤ ENNReal.ofReal (1+ε i) * singularRadialMeasure μ A)
    {a : ℝ} (ha : 0 < a) (ht : Tendsto (fun i => s i / volumeFactor (L i)) atTop (𝓝 a))
    (f : E → ℝ≥0∞) {b : ℝ≥0∞}
    (hb : Tendsto (fun i => ∫⁻ x, f x ∂(singularRadialMeasure μ).map (D i)) atTop (𝓝 b)) :
    Tendsto (fun i => ∫⁻ x, f x ∂((ENNReal.ofReal (volumeFactor (L i)))⁻¹ •
      (ν i).map (T i).symm)) atTop (𝓝 (ENNReal.ofReal a * b)) := by
  refine projected_test_squeeze _ (fun i => ENNReal.ofReal (s i / volumeFactor (L i)) •
    (singularRadialMeasure μ).map (D i)) he
    (fun i => projected_sandwich μ (T i) (L i) (D i) (hs i) (hDT i) (ν i) (hν i)) f ?_
  simp only [lintegral_smul_measure,smul_eq_mul]
  exact ENNReal.Tendsto.mul (ENNReal.continuous_ofReal.continuousAt.tendsto.comp ht)
    (Or.inl (ENNReal.ofReal_pos.mpr ha).ne') hb (Or.inr ENNReal.ofReal_ne_top)
end P21481
