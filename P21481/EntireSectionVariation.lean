import Mathlib.Analysis.Convex.Measure
import P21481.LimitHeight
import P21481.GradientVariation
open MeasureTheory Metric Set
open scoped ENNReal
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem entire_section_variation (μ : Measure E) [μ.IsAddHaarMeasure]
    {u : E → ℝ} (h0 : u 0 = 0) {v R : ℝ} (hv : 0 < v)
    (hs : sectionAt univ u v ⊆ closedBall (0:E) R) :
    (∫⁻ x in sectionAt univ u v, ENNReal.ofReal ‖gradient (entireDual u) x‖ ∂μ) ≤
      chordBound μ R v := by
  have hc := sectionAt_convex univ u v
  have hf : ∀ᵐ y ∂μ, y ∉ frontier (sectionAt univ u v) := by
    rw [ae_iff]
    simpa using hc.addHaar_frontier μ
  have he : sectionAt univ u v =ᵐ[μ] interior (sectionAt univ u v) := by
    filter_upwards [hf] with x hx
    apply propext
    exact ⟨fun h => Classical.byContradiction fun hn => hx ⟨subset_closure h, hn⟩, fun h => interior_subset h⟩
  rw [Measure.restrict_congr_set he]
  refine gradient_variation μ hv.le isOpen_interior
    ((entireDual_convex u v).subset interior_subset hc.interior) ?_ (interior_subset.trans hs)
  intro x hx
  have H := entireDual_bounds h0 (interior_subset hx)
  exact ⟨H.1,H.2.1⟩

end P21481
