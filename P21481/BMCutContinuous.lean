import P21481.BMSlice
open MeasureTheory Set Metric Filter Topology
open scoped ENNReal Pointwise
namespace P21481
variable {ι : Type*} [Fintype ι]

theorem bm_cut_continuous {U : Set (ι → ℝ)} (hu : IsOpen U) (hf : volume U ≠ ∞) (i : ι) :
    Continuous fun t => volume.real (bmBelow U i t) := by
  let f (t : ℝ) := (bmBelow U i t).indicator (fun _ => (1 : ℝ))
  have he (t : ℝ) : volume.real (bmBelow U i t) = ∫ x, f t x := by
    exact (integral_indicator_one (μ := volume) (bm_below_open hu i t).measurableSet).symm
  simp_rw [he]
  refine continuous_iff_continuousAt.mpr fun t => ?_
  have hi : Integrable (U.indicator fun _ => (1:ℝ)) volume :=
    (integrable_indicator_iff hu.measurableSet).mpr (integrableOn_const hf)
  refine continuousAt_of_dominated (F := f) ?_ ?_ hi ?_
  · exact Eventually.of_forall fun t =>
      (measurable_const.indicator (bm_below_open hu i t).measurableSet).aestronglyMeasurable
  · refine Eventually.of_forall fun r => Eventually.of_forall fun x => ?_
    by_cases h : x ∈ U <;> by_cases k : x i < r <;> simp [f,bmBelow,h,k]
  filter_upwards [bm_ae_ne i t] with x hx
  apply tendsto_const_nhds.congr'
  rcases hx.lt_or_gt with h|h
  · filter_upwards [lt_mem_nhds h] with r hr
    by_cases hu : x ∈ U <;> simp [f,bmBelow,h,hr,hu]
  filter_upwards [gt_mem_nhds h] with r hr
  simp [f,bmBelow,not_lt.mpr h.le,not_lt.mpr hr.le]
end P21481
