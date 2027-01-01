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

theorem plane_exact_volume_floor (u : EntirePotential μ)
    {D : ℝ} (hD : 0 < D) (hu : u.ν = ENNReal.ofReal D • singularRadialMeasure μ)
    {t : ℝ} (ht : 0 < t) (hd : 0 < diam (sectionAt univ u.f t)) :
    D*(t / diam (sectionAt univ u.f t)) ≤ μ.real (sectionAt univ u.f t) := by
  let K := sectionAt univ u.f t
  have hk : IsCompact K := sectionAt_isCompact one_pos ht.le (subset_univ _)
    ((u.convex.continuousOn isOpen_univ).mono (subset_univ _))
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
  have hh := measure_mono (μ := μ) hs
  rw [← u.mass _ measurableSet_ball,hu,Measure.smul_apply,
    singularRadialMeasure_ball μ hr] at hh
  have hi := ENNReal.toReal_mono (hk.measure_lt_top (μ:=μ)).ne hh
  change D*(t / diam K) ≤ (μ K).toReal
  simpa only [smul_eq_mul,ENNReal.toReal_mul,ENNReal.toReal_ofReal hD.le,
    ENNReal.toReal_ofReal hr.le] using hi
end P21481
