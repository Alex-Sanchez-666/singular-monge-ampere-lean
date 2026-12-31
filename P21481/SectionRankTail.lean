import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import P21481.CutoffLemma
open TopologicalSpace MeasureTheory Metric Set
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem section_rank_tail (μ : Measure E) [μ.IsAddHaarMeasure]
    {u : E → ℝ} (hc : ConvexOn ℝ univ u) (h0 : u 0 = 0)
    {v R : ℝ} (hv : 0 < v) (hs : sectionAt univ u v ⊆ closedBall (0:E) R)
    {S : Set E} (hm : MeasurableSet S) (hi : slopeImage univ u S ⊆ sectionAt univ u v)
    {N : ℝ} (hf : ∀ x ∈ S, N ≤ ‖x‖) :
    ENNReal.ofReal N * μ (slopeImage univ u S) ≤ chordBound μ R v := by
  have he := section_inverse_mass μ hc h0 v S hm
  rw [inter_eq_self_of_subset_left hi,Measure.map_apply (gradient_measurable _) hm] at he
  rw [← he]
  have hg : Measurable (fun x => ENNReal.ofReal ‖gradient (entireDual u) x‖) :=
    (gradient_measurable _).norm.ennreal_ofReal
  refine le_trans ?_ ((mul_meas_ge_le_lintegral (μ := μ.restrict (sectionAt univ u v))
    hg (ENNReal.ofReal N)).trans (entire_section_variation μ h0 hv hs))
  exact mul_le_mul_of_nonneg_left (measure_mono (fun x hx => ENNReal.ofReal_le_ofReal (hf _ hx))) zero_le

end P21481
