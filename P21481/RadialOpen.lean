import P21481.CartesianDensity
import P21481.RadialBounds
open Set Metric MeasureTheory
open scoped ENNReal Pointwise
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Nontrivial E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [μ.IsAddHaarMeasure]

theorem radial_open_finite {G : Set E} (ho : IsOpen G) (hg : G.Nonempty)
    (hz : (0:E) ∉ G) (hb : Bornology.IsBounded G) :
    0 < singularRadialMeasure μ G ∧ singularRadialMeasure μ G ≠ ∞ := by
  obtain ⟨x,hx⟩ := hg
  have hn : x ≠ 0 := fun h => hz (h ▸ hx)
  obtain ⟨r,m,M,hr,hm,_,H⟩ := radial_local_bounds μ hn
  obtain ⟨s,hs,hsG⟩ := Metric.isOpen_iff.mp ho x hx
  have hp := lt_min hr hs
  have hi := (H (ball x (min r s)) measurableSet_ball
    ((ball_subset_ball (min_le_left _ _)).trans ball_subset_closedBall)).1
  constructor
  · exact (pos_iff_ne_zero.mpr (mul_ne_zero (ENNReal.ofReal_pos.mpr hm).ne' (measure_ball_pos μ x hp).ne')).trans_le
      (hi.trans (measure_mono ((ball_subset_ball (min_le_right _ _)).trans hsG)))
  obtain ⟨R,hR,h⟩ := hb.subset_closedBall_lt 0 (0:E)
  exact ne_of_lt ((measure_mono h).trans_lt (by
    rw [singularRadialMeasure_closedBall μ hR]
    exact ENNReal.ofReal_lt_top))
end P21481
