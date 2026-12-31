import P21481.SectionPushRight
import P21481.HeightLossIntegral
import P21481.LimitFunctionalAC
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import P21481.NormalizedFunctionalLimit
import P21481.VolumeFactor
open TopologicalSpace MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem body_mass_right (μ : Measure E) [μ.IsAddHaarMeasure]
    {B : ℝ → NonemptyCompacts E} {v : ℝ} (hv : 0 < v)
    (hm : MonotoneOn (fun t => (B t : Set E)) (Ioi 0))
    (ht : Tendsto B (𝓝[>] v) (𝓝 (B v))) :
    Tendsto (fun w => μ.real (B w : Set E)) (𝓝[>] v) (𝓝 (μ.real (B v : Set E))) := by
  have h : Tendsto (fun w => μ (B w : Set E)) (𝓝[>] v) (𝓝 (μ (⋂ w > v, (B w : Set E)))) := by
    apply tendsto_measure_biInter_gt
    · exact fun w _ => (B w).isCompact.measurableSet.nullMeasurableSet
    · exact fun i j hi hij => hm (hv.trans hi) ((hv.trans hi).trans_le hij) hij
    exact ⟨v+1,by linarith,(B (v+1)).isCompact.measure_lt_top.ne⟩
  rw [right_section_inter hv hm ht] at h
  exact (ENNReal.tendsto_toReal ((B v).isCompact.measure_lt_top (μ := μ)).ne).comp h

end P21481
