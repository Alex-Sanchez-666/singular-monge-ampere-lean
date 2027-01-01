import P21481.RadialOpen
import P21481.SlopeImageHeightMul
open MeasureTheory Set Metric Filter Topology
open scoped ENNReal Pointwise RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
open TopologicalSpace

variable [Nontrivial E] [MeasurableSpace E] [BorelSpace E]

theorem radial_no_expanded_slopes (μ : Measure E) [μ.IsAddHaarMeasure]
    {G D F : Set E} {V W : E → ℝ} (ho : IsOpen G) (hn : G.Nonempty)
    (hb : Bornology.IsBounded G)
    (hv : μ (slopeImage D V G) = singularRadialMeasure μ G)
    (hw : μ (slopeImage F W G) = singularRadialMeasure μ G)
    {c b : ℝ} (hc : 1 < c)
    (hi : slopeImage F (fun y => c * W y + b) G ⊆ slopeImage D V G) : False := by
  have hpos : 0 < singularRadialMeasure μ G ∧ singularRadialMeasure μ G ≠ ∞ := by
    by_cases hz : (0:E) ∈ G
    · obtain ⟨r,hr,hs⟩ := Metric.isOpen_iff.mp ho 0 hz
      obtain ⟨R,hR,ht⟩ := hb.subset_closedBall_lt 0 (0:E)
      constructor
      · apply lt_of_lt_of_le _ (measure_mono hs)
        rw [singularRadialMeasure_ball μ hr]
        exact ENNReal.ofReal_pos.mpr hr
      exact ne_of_lt ((measure_mono ht).trans_lt (by
        rw [singularRadialMeasure_closedBall μ hR]; exact ENNReal.ofReal_lt_top))
    exact radial_open_finite μ ho hn hz hb
  have hs : slopeImage F (fun y => c * W y) G ⊆ slopeImage D V G := by
    rintro p ⟨x,hx,hp⟩
    apply hi
    refine ⟨x,hx,?_⟩
    intro y hy
    linarith [hp y hy]
  have hm := measure_mono (μ:=μ) hs
  have h := zero_lt_one.trans hc
  rw [slope_image_height_mul _ _ _ h,μ.addHaar_smul_of_nonneg h.le,hv,hw] at hm
  have ht := ENNReal.toReal_mono hpos.2 hm
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity)] at ht
  exact (lt_mul_of_one_lt_left (ENNReal.toReal_pos hpos.1.ne' hpos.2)
    (one_lt_pow₀ hc Module.finrank_pos.ne')).not_ge ht

end P21481
