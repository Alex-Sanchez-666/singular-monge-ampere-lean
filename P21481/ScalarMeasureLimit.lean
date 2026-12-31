import P21481.ScalarSectionRadius
import P21481.ProjectedScaleTransfer
import P21481.SectionFunctionalScale
open TopologicalSpace MeasureTheory Metric Set Filter Topology
open scoped Pointwise ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

variable [MeasurableSpace E] [BorelSpace E]

theorem scalar_measure_limit (μ : Measure E) [μ.IsAddHaarMeasure]
    (T L : ℕ → E ≃ₗ[ℝ] E) {s ε : ℕ → ℝ} (hs : ∀ i, 0 < s i)
    (hT : ∀ i x, T i x = s i • x) (hL : ∀ i, volumeFactor (L i) = s i)
    (he : Tendsto ε atTop (𝓝 0)) (ν : ℕ → Measure E)
    (hν : ∀ i (A : Set E), MeasurableSet A →
      ENNReal.ofReal (1-ε i) * singularRadialMeasure μ A ≤ ν i A ∧
      ν i A ≤ ENNReal.ofReal (1+ε i) * singularRadialMeasure μ A) :
    CompactTestLimit (fun i => (ENNReal.ofReal (volumeFactor (L i)))⁻¹ •
      (ν i).map (T i).symm) (singularRadialMeasure μ) := by
  intro g _ _ _
  refine projected_test_squeeze _ (fun _ => singularRadialMeasure μ) he ?_ _ tendsto_const_nhds
  intro i
  have h := projected_sandwich μ (T i) (L i) (LinearEquiv.refl ℝ E) (hs i) (hT i) (ν i) (hν i)
  have hm : (singularRadialMeasure μ).map (LinearEquiv.refl ℝ E) = singularRadialMeasure μ :=
    Measure.map_id
  simpa only [hL i,div_self (hs i).ne',hm,ENNReal.ofReal_one,one_smul] using h

end P21481
