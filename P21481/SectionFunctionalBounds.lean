import P21481.IntegratedVolumeLower
import P21481.HeightValueBounds
import P21481.NormalizedFunctionalLimit
import P21481.VolumeFactor
open TopologicalSpace MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem section_functional_bounds (μ : Measure E) [μ.IsAddHaarMeasure]
    {u : E → ℝ} (hn : ∀ z, 0 ≤ u z) {K : NonemptyCompacts E}
    {v : ℝ} (hv : 0 < v) (hk : (K : Set E) = sectionAt univ u v)
    {σ : Measure E} (hσ : ∀ S, MeasurableSet S → σ S = μ (slopeImage univ u S))
    (β : ℝ) {γ : ℝ} (hg : 0 ≤ γ) :
    (1+γ) * (1/2:ℝ)^(Module.finrank ℝ E+1) * (μ.real (K : Set E) / v^γ) ≤
      sectionFunctional μ σ u K β γ v ∧
    sectionFunctional μ σ u K β γ v ≤ (1+γ) * (1+1/β^2) * (μ.real (K : Set E) / v^γ) := by
  refine heightValue_bounds _ hg hv (K.isCompact.measure_lt_top (μ := μ)).ne ?_ ?_
    (strict_polar_bound μ hn hv hk hσ)
  · rw [hk]
    exact integrated_volume_lower μ hn hv
  rw [hk]
  exact integrated_volume_bound μ u

end P21481
