import P21481.PlaneGreenWithGrowth
import P21481.PlaneAxisProfile
open MeasureTheory Set Filter Topology
namespace P21481
noncomputable section

variable {U X Y : ℝ × ℝ → ℝ} {T : ℝ → ℝ → ℝ}

theorem plane_green_of_profile {c P D : ℝ} {M : ℝ → ℝ} (hc : 0 < c) (hp : 1 < P)
    (h0 : U (0,0) = 0) (he : PlaneHessian c X Y)
    (hxx : ∀ x y : ℝ, y ≠ 0 → ContinuousAt (PlaneXX X) (x,y))
    (hd : 0 ≤ D)
    (hu : ∀ x : ℝ, 0 ≤ U (x,0))
    (hM : ∀ᶠ r in atTop, 0 < M r)
    (hg : Tendsto (fun r => Real.log (M r)/Real.log r) atTop (𝓝 2))
    (hplus : Tendsto (fun r => U (r,0)/M r) atTop (𝓝 1))
    (hminus : Tendsto (fun r => U (-r,0)/M r) atTop (𝓝 1))
    (hsup : ∀ x y u v, U (x,y) + X (x,y)*(u-x) + Y (x,y)*(v-y) ≤ U (u,v))
    (hm : ∀ x t y : ℝ, x<t → 2*U ((x+t)/2,y) < U (x,y)+U (t,y))
    (hx : Continuous X) (hy : Continuous Y)
    (hv : ∀ x y : ℝ, |Y (x,y)|^8 ≤ D*(1+|x|+|y|)) :
    ∃ T, PlaneCoordinates U X Y T ∧
    (∀ p y, planeLegendre U T p y = ⨆ x : ℝ, p*x - U (x,y)) ∧
    Integrable (Function.uncurry (planeSource c P (planeAverage (planeLegendre U T)) (planeQ T)))
      ((volume.restrict (Ioi 0)).prod volume) ∧
    (∫ y in Ioi (0:ℝ), ∫ p, deriv (planeRow c P y) p *
      ((Real.arsinh (T p y / y) - (T p y - T p 0)/y +
        (Real.arsinh (T p (-y) / y) - (T p (-y) - T p 0)/y))/2)) = 0 := by
  obtain ⟨A,ha,hl⟩ := plane_axis_profile hu hM hg hplus hminus
  exact plane_green_with_growth hc hp h0 he hxx ha hd hu hl hsup hm hx hy hv

end
end P21481
