import P21481.DistanceExtension
import P21481.WeightedVarianceBound
import P21481.ClipCenter
import P21481.PositionFatou
open TopologicalSpace Metric Set Filter Topology MeasureTheory
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem distanceExtension_convex {A : Set E} (ha : IsCompact A) (hn : A.Nonempty)
    {f : E → ℝ} (hf : ContinuousOn f A) (hc : ConvexOn ℝ A f) {L : ℝ} (hL : 0 ≤ L) :
    ConvexOn ℝ univ (distanceExtension A f L) := by
  refine ⟨convex_univ,?_⟩
  intro x _ y _ a b ha' hb hab
  have hh := distanceExtension_attains ha hn hf L
  obtain ⟨u,hu,he,_⟩ := hh x
  obtain ⟨v,hv,he',_⟩ := hh y
  obtain ⟨_,_,_,hl⟩ := hh (a • x + b • y)
  refine le_trans (hl _ (hc.1 hu hv ha' hb hab)) ?_
  have ht : dist (a • x + b • y) (a • u + b • v) ≤ a * dist x u + b * dist y v := by
    rw [dist_eq_norm,dist_eq_norm,dist_eq_norm,add_sub_add_comm,← smul_sub,← smul_sub]
    simpa only [norm_smul,Real.norm_of_nonneg ha',Real.norm_of_nonneg hb] using
      norm_add_le (a • (x-u)) (b • (y-v))
  have hs := hc.2 hu hv ha' hb hab
  rw [he,he']
  simp only [smul_eq_mul] at hs ⊢
  linarith only [hs,mul_le_mul_of_nonneg_left ht hL]

end P21481
