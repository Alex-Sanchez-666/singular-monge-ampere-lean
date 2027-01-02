import P21481.ContactSumProof
import P21481.RayContinuation
open Set MeasureTheory Metric Filter Topology
open scoped RealInnerProductSpace ENNReal
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [μ.IsAddHaarMeasure]

theorem ray_continuation_proved [Nontrivial E] {e : E} {a : ℕ}
    (ha : 0 < a) (hd : Module.finrank ℝ E = a+3) (he : ‖e‖ = 1) :
    let X := rayDomain e a
    let u := supportConjugate X (rayH e a)
    let g := extQuantile X u
    let v := g + exteriorPenalty
    extDomain X u = univ ∧ {x | g x = 0} = missingRay e ∧
    μ (slopeImage univ g (ball (0:E) 1)ᶜ) = 0 ∧
    EqOn v g (closedBall (0:E) 1) ∧
    {x | v x = 0} = missingRay e ∩ closedBall (0:E) 1 ∧
    (∀ x : E, 1 < ‖x‖ → ∀ r > (0:ℝ), 0 < μ (slopeImage univ v (ball x r))) ∧
    ∀ R > (0:ℝ), ∃ δ > 0, ∀ C > (0:ℝ), ∃ ε₀ > 0, ∀ ε ∈ Ioc 0 ε₀,
      let S := {x ∈ closedBall (-e) R | v x - ε * (⟪-e,x-(-e)⟫ + δ) < 0}
      IsOpen S ∧ Convex ℝ S ∧ -e ∈ S ∧ ∀ (L : E ≃ₗ[ℝ] E) (b : E),
        let A := cutChart L b
        let t := volumeFactor L ^ (2/(Module.finrank ℝ E:ℝ))
        1 ≤ μ.real (A '' S) →
        C < μ.real (slopeImage (A '' univ) (fun y => t * v (A.symm y)) (A '' S)) := by
  exact ray_continuation μ ha hd he
    (contact_sum_proved (ray_realization μ ha hd he).1.2.2.1 (rayDomain_convex ha he))
end P21481
