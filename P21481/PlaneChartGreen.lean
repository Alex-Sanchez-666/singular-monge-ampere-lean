import P21481.PlaneChartMidpoint
import P21481.PlaneFastAxis
import P21481.PlaneGreenOfProfile
open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace
namespace P21481
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {f : E → ℝ}


def PlaneGreenIdentity (U X Y : ℝ × ℝ → ℝ) (c P : ℝ) : Prop :=
    ∃ T, PlaneCoordinates U X Y T ∧
    (∀ p y, planeLegendre U T p y = ⨆ x : ℝ, p*x - U (x,y)) ∧
    Integrable (Function.uncurry (planeSource c P (planeAverage (planeLegendre U T)) (planeQ T)))
      ((volume.restrict (Ioi 0)).prod volume) ∧
    (∫ y in Ioi (0:ℝ), ∫ p, deriv (planeRow c P y) p *
      ((Real.arsinh (T p y / y) - (T p y - T p 0)/y +
        (Real.arsinh (T p (-y) / y) - (T p (-y) - T p 0)/y))/2)) = 0

/-- Remaining analytic inputs in a frame aligned with the limiting line. -/
def PlaneRegularInput (f : E → ℝ) (e w : E) (c : ℝ) : Prop :=
  let X := planeGradient f e w e
  let Y := planeGradient f e w w
  PlaneHessian c X Y ∧
  (∀ x y : ℝ, y ≠ 0 → ContinuousAt (PlaneXX X) (x,y)) ∧
  ∃ D ≥ (0:ℝ), ∀ x y : ℝ, |Y (x,y)|^8 ≤ D*(1+|x|+|y|)

theorem plane_chart_green {c P : ℝ} (hc : 0 < c) (hp : 1 < P)
    (hz : f 0 = 0) (hn : ∀ z, 0 ≤ f z)
    (hs : StrictConvexOn ℝ univ f) (hd : Differentiable ℝ f)
    (e w : E) (he : ‖e‖ = 1) (hr : PlaneRegularInput f e w c)
    (hg : Tendsto (fun r => Real.log (sphereMaximum f r)/Real.log r) atTop (𝓝 2))
    (hplus : Tendsto (fun r : ℝ => f (r • e)/sphereMaximum f r) atTop (𝓝 1))
    (hminus : Tendsto (fun r : ℝ => f ((-r) • e)/sphereMaximum f r) atTop (𝓝 1)) :
    PlaneGreenIdentity (f ∘ planeChart e w) (planeGradient f e w e) (planeGradient f e w w) c P := by
  obtain ⟨heq,hxx,D,hD,hv⟩ := hr
  have hM := plane_maximum_positive (fun r : ℝ => hn (r • e)) hplus
  have hcv := hs.convexOn
  exact plane_green_of_profile hc hp (by simp [planeChart,hz]) heq hxx hD (fun x => hn _)
    hM hg (by simpa [planeChart] using hplus) (by simpa [planeChart] using hminus)
    (plane_gradient_support hcv hd e w) (plane_chart_midpoint hs he w)
    (plane_gradient_continuous hcv hd e w e) (plane_gradient_continuous hcv hd e w w) hv

end
end P21481
