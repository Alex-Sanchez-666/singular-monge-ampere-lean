import P21481.NestedLimitSections
import Mathlib.MeasureTheory.Measure.Continuity
import P21481.CutIntegral
open TopologicalSpace MeasureTheory Set Filter Topology
open scoped ENNReal
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]

theorem section_push_right (μ : Measure E) [IsFiniteMeasureOnCompacts μ]
    {B : ℝ → NonemptyCompacts E} {v : ℝ} (hv : 0 < v)
    (hm : MonotoneOn (fun t => (B t : Set E)) (Ioi 0))
    (ht : Tendsto B (𝓝[>] v) (𝓝 (B v))) {G : E → E} (hg : Measurable G)
    (S : Set E) (hS : MeasurableSet S) :
    Tendsto (fun w => (μ.restrict (B w : Set E)).map G S) (𝓝[>] v)
      (𝓝 ((μ.restrict (B v : Set E)).map G S)) := by
  let F := fun w => (G ⁻¹' S) ∩ (B w : Set E)
  have he : (⋂ w > v, F w) = F v := by
    unfold F
    rw [← right_section_inter hv hm ht]
    ext x
    simp only [mem_iInter,mem_inter_iff]
    constructor
    · intro h
      exact ⟨(h (v+1) (by linarith)).1,fun w hw => (h w hw).2⟩
    exact fun h w hw => ⟨h.1,h.2 w hw⟩
  have hl : Tendsto (μ ∘ F) (𝓝[>] v) (𝓝 (μ (⋂ w > v, F w))) := by
    apply tendsto_measure_biInter_gt
    · exact fun w _ => ((hg hS).inter (B w).isCompact.measurableSet).nullMeasurableSet
    · exact fun i j hi hij => fun _ hx => ⟨hx.1,hm (hv.trans hi) ((hv.trans hi).trans_le hij) hij hx.2⟩
    exact ⟨v+1,by linarith,((measure_mono inter_subset_right).trans_lt
      (B (v+1)).isCompact.measure_lt_top).ne⟩
  rw [he] at hl
  simpa only [Measure.map_apply hg hS,Measure.restrict_apply (hg hS),Function.comp_def,F] using hl

end P21481
