import P21481.IntegratedVolumeScale
import P21481.StrictPolarScale
import P21481.HeightValueScale
import P21481.NormalizedFunctionalLimit
import P21481.VolumeFactor
open TopologicalSpace MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem section_functional_scale (μ : Measure E) [μ.IsAddHaarMeasure]
    (T L : E ≃ₗ[ℝ] E) {t : ℝ} (ht : 0 < t)
    (hp : ∀ x y, ⟪L y,T x⟫ = t * ⟪y,x⟫) {K A : NonemptyCompacts E}
    (hk : (A : Set E) = L ⁻¹' (K : Set E)) {v : ℝ} (hv : 0 < v)
    {u : E → ℝ} {ν σ : Measure E}
    (hν : ∀ S, MeasurableSet S → ν S = μ (slopeImage univ u S))
    (hσ : ∀ S, MeasurableSet S → σ S = μ (slopeImage univ (fun z => u (T z) / t) S))
    (β γ : ℝ) :
    sectionFunctional μ ν u K β γ (t*v) / (volumeFactor L / t ^ γ) =
      sectionFunctional μ σ (fun z => u (T z) / t) A β γ v := by
  unfold sectionFunctional
  rw [integrated_volume_scale μ T L ht hp,strict_polar_scale μ T L ht hp hk v hν hσ,
    heightValue_scale ht (volumeFactor_pos L) hv]

end P21481
