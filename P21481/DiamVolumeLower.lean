import P21481.LeastProjectedFull
import P21481.LateFamilyNonempty
import P21481.IntegratedVolumeLimit
open MeasureTheory Set Metric Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

open TopologicalSpace
open scoped ENNReal Pointwise
variable [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [μ.IsAddHaarMeasure]

theorem EntirePotential.diam_volume_lower (u : EntirePotential μ)
    (hp : u.Pinched (1/2)) {t : ℝ} (ht : 0 < t) :
    t / diam (sectionAt univ u.f t) ≤ 2 * μ.real (sectionAt univ u.f t) := by
  let K := sectionAt univ u.f t
  have hk : IsCompact K := sectionAt_isCompact one_pos ht.le (subset_univ _)
    ((u.convex.continuousOn isOpen_univ).mono (subset_univ _))
  have hd : 0 < diam K := u.section_diameter_positive le_rfl hp t ht
  have hz : (0:E) ∈ K := by
    intro z _
    rw [inner_zero_left]
    linarith [u.nonneg z]
  have hs : slopeImage univ u.f (ball (0:E) (t/diam K)) ⊆ K := by
    rintro y ⟨x,hx,hy⟩
    apply section_level_test (fun z _ => u.nonneg z) ht (mem_univ x) _ hy
    intro p hpk
    have hn : ‖p‖ ≤ diam K := by simpa using dist_le_diam_of_mem hk.isBounded hpk hz
    exact (real_inner_le_norm _ _).trans_lt
      ((mul_le_mul_of_nonneg_right hn (norm_nonneg x)).trans_lt
        (by rw [mul_comm]; exact (lt_div_iff₀ hd).mp (mem_ball_zero_iff.mp hx)))
  have hr := div_pos ht hd
  have hh := (hp (ball (0:E) (t/diam K)) measurableSet_ball).1
  rw [u.mass _ measurableSet_ball,singularRadialMeasure_ball μ hr] at hh
  have hi := ENNReal.toReal_mono (hk.measure_lt_top (μ:=μ)).ne (hh.trans (measure_mono hs))
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (by norm_num : (0:ℝ) ≤ 1-1/2),
    ENNReal.toReal_ofReal hr.le] at hi
  change t / diam K ≤ 2 * (μ K).toReal
  linarith

end P21481
