import P21481.HalfBallSlopes
import P21481.EntireMassBounds
open MeasureTheory Set Metric Filter Topology
open scoped ENNReal
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {μ : Measure E} [μ.IsAddHaarMeasure]

theorem half_ball_mass_lower [Nontrivial E] (u : EntirePotential μ) (hu : u.Pinched (1/2))
    {R M : ℝ} (hr : 0 < R) (hm : 0 < M) (h : ∀ z ∈ ball (0:E) R, u.f z ≤ M) :
    R/4 ≤ μ.real (sectionAt univ u.f M) := by
  have hh := (hu (ball (0:E) (R/2)) measurableSet_ball).1
  rw [u.mass _ measurableSet_ball,singularRadialMeasure_ball μ (half_pos hr)] at hh
  have hk := (entireSection u.convex u.nonneg M).isCompact
  rw [entireSection_coe _ _ hm] at hk
  have hc := ENNReal.toReal_mono (hk.measure_lt_top (μ := μ)).ne
    (hh.trans (measure_mono (half_ball_slopes_in_section u.nonneg h)))
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (by norm_num : (0:ℝ) ≤ 1-1/2),
    ENNReal.toReal_ofReal (half_pos hr).le] at hc
  rw [measureReal_def]
  linarith

end P21481
