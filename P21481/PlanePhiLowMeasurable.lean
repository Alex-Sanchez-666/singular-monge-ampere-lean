import P21481.PlanePhiJoint1
open MeasureTheory Set
namespace P21481

theorem plane_phi_low_measurable {c P Y : ℝ} (hc : 0 < c) (hp : 0 < P)
    {q : ℝ → ℝ} (hq : Measurable q) :
    AEStronglyMeasurable (fun z : ℝ × ℝ =>
      (deriv (fun x => planePhi c P x z.1) z.2 - deriv (planeK (P^2)) z.2) *
      Real.arsinh (q z.2/z.1)) ((volume.restrict (Ioc 0 Y)).prod volume) := by
  have h : ContinuousOn (fun z : ℝ × ℝ => deriv (fun x => planePhi c P x z.1) z.2)
      (Ioc 0 Y ×ˢ (univ : Set ℝ)) :=
    fun z hz => (plane_phi_joint1 hc hz.1.1 hp z.2).continuousWithinAt
  nth_rw 2 [← Measure.restrict_univ (μ := (volume : Measure ℝ))]
  rw [Measure.prod_restrict]
  exact ((h.aestronglyMeasurable (measurableSet_Ioc.prod MeasurableSet.univ)).sub
    ((measurable_deriv _).comp measurable_snd).aestronglyMeasurable).mul
      (Real.continuous_arsinh.measurable.comp ((hq.comp measurable_snd).div
        measurable_fst)).aestronglyMeasurable
end P21481
