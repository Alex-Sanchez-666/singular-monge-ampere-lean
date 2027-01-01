import P21481.CylinderGrowth
import P21481.DualCylinder
open MeasureTheory Set Metric Filter Topology
open scoped ENNReal Pointwise RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
open TopologicalSpace

variable [MeasurableSpace E] [BorelSpace E]

theorem cylinder_section_volume (μ : Measure E) [μ.IsAddHaarMeasure]
    (V : Submodule ℝ E) {f : E → ℝ} (hn : ∀ x, 0 ≤ f x)
    (hc : ConvexOn ℝ univ f)
    (hj : IsCompact (closure (Vᗮ.orthogonalProjectionOnto '' dualEffective f))) :
    ∃ A > (0:ℝ), ∀ t > (0:ℝ), 0 < diam (sectionAt univ f t) →
      μ.real (sectionAt univ f t) ≤ A * diam (sectionAt univ f t)^Module.finrank ℝ V := by
  obtain ⟨B,hB,hb⟩ := hj.isBounded.exists_pos_norm_le
  let K := closedBall (0:E) (B+2)
  have hK : μ K ≠ ⊤ := measure_closedBall_lt_top.ne
  refine ⟨μ.real K + 1,by positivity,?_⟩
  intro t ht hd
  have hz : (0:E) ∈ sectionAt univ f t := by
    intro x _
    rw [inner_zero_left]
    linarith [hn x]
  have hcomp := sectionAt_isCompact (u:=f) one_pos ht.le (subset_univ _)
    ((hc.continuousOn isOpen_univ).mono (subset_univ _))
  have hs (x) (hx : x ∈ sectionAt univ f t) : ‖x - V.starProjection x‖ ≤ B := by
    rw [← V.starProjection_orthogonal_val]
    exact hb _ (subset_closure (mem_image_of_mem _ (show x ∈ dualEffective f from ⟨t,ht,hx⟩)))
  have hr (x) (hx : x ∈ sectionAt univ f t) : ‖x‖ ≤ diam (sectionAt univ f t)*2 := by
    have h := dist_le_diam_of_mem hcomp.isBounded hx hz
    rw [dist_zero_right] at h
    linarith
  have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hK)
    (cylinder_haar_growth μ V hd hs hr)
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity),mul_comm] at h
  exact h.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity))

end P21481
