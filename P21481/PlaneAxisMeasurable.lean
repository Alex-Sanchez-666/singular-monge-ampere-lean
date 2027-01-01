import P21481.PlaneSlopeMoment
import Mathlib.MeasureTheory.Integral.Prod
open MeasureTheory Set
namespace P21481

theorem plane_axis_measurable {q : ℝ → ℝ} (hq : Continuous q)
    {s : ℝ → ℝ} (hs : Continuous s) {S : Set ℝ} (hm : MeasurableSet S)
    (hp : ∀ y ∈ S, 0 < s y) :
    AEStronglyMeasurable (fun y => planeA q (s y)) (volume.restrict S) := by
  let f := fun z : ℝ × ℝ => deriv (planeK ((s z.1)^2)) z.2 * q z.2
  have h : ContinuousOn f (S ×ˢ (univ : Set ℝ)) := by
    apply ContinuousOn.congr (f := fun z : ℝ × ℝ =>
      -3*(s z.1)^2*z.2/(2*Real.sqrt (z.2^2+(s z.1)^2)^5)*q z.2)
    · apply ContinuousOn.mul _ (hq.comp continuous_snd).continuousOn
      refine ContinuousOn.div (by fun_prop) (by fun_prop) ?_
      intro z hz
      have := hp z.1 hz.1
      positivity
    intro z hz
    unfold f
    rw [(planeK_dp (pow_pos (hp z.1 hz.1) 2) z.2).deriv]
  have hf : AEStronglyMeasurable f ((volume.restrict S).prod volume) := by
    nth_rw 2 [← Measure.restrict_univ (μ := (volume : Measure ℝ))]
    rw [Measure.prod_restrict]
    exact h.aestronglyMeasurable (hm.prod MeasurableSet.univ)
  exact hf.integral_prod_right'.neg
end P21481
