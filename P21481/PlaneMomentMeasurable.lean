import P21481.PlanePhiJoint1
import P21481.PlaneSmoothedMoment
open MeasureTheory Set
namespace P21481

theorem plane_moment_measurable {c P : ℝ} (hc : 0 < c) (hp : 0 < P)
    {q : ℝ → ℝ} (hq : Continuous q) {S : Set ℝ} (hs : MeasurableSet S) (hu : S ⊆ Ioi 0) :
    AEStronglyMeasurable (fun y => planeSmoothedMoment c P y q) (volume.restrict S) := by
  let f := fun z : ℝ × ℝ => deriv (fun x => planePhi c P x z.1) z.2 * q z.2
  have h : ContinuousOn f (S ×ˢ (univ : Set ℝ)) := by
    intro z hz
    exact ((plane_phi_joint1 hc (hu hz.1) hp z.2).mul
      (hq.comp continuous_snd).continuousAt).continuousWithinAt
  have hm : AEStronglyMeasurable f ((volume.restrict S).prod volume) := by
    nth_rw 2 [← Measure.restrict_univ (μ := (volume : Measure ℝ))]
    rw [Measure.prod_restrict]
    exact h.aestronglyMeasurable (hs.prod MeasurableSet.univ)
  exact hm.integral_prod_right'.neg
end P21481
