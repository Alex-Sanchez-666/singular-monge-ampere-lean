import P21481.PlaneGreenCoordinates
import P21481.PlaneAxisUpper
import P21481.PlaneCoordinatesExist
import P21481.PlaneLegendreSup
open MeasureTheory Set Filter Topology
namespace P21481
noncomputable section

variable {U X Y : ℝ × ℝ → ℝ} {T : ℝ → ℝ → ℝ}

theorem plane_green_normalized {c P A D : ℝ} (hc : 0 < c) (hp : 1 < P)
    (h0 : U (0,0) = 0) (he : PlaneHessian c X Y)
    (ha : 0 ≤ A) (hd : 0 ≤ D)
    (hl : ∀ x : ℝ, |x| * Real.sqrt |x| ≤ A*(1+2*U (x/2,0)))
    (hsup : ∀ x y u v, U (x,y) + X (x,y)*(u-x) + Y (x,y)*(v-y) ≤ U (u,v))
    (hm : ∀ x t y : ℝ, x<t → 2*U ((x+t)/2,y) < U (x,y)+U (t,y))
    (hx : Continuous X) (hy : Continuous Y)
    (hv : ∀ x y : ℝ, |Y (x,y)|^8 ≤ D*(1+|x|+|y|)) :
    ∃ T, PlaneCoordinates U X Y T ∧
    (∀ p y, planeLegendre U T p y = ⨆ x : ℝ, p*x - U (x,y)) ∧
    ((∀ a > 0, ∀ b ≥ a, ∀ R ≥ (0:ℝ), PlaneBoxIntegrable c P
      (planeAverage (planeLegendre U T)) (planeQ T) a b (-R) R) →
    Integrable (Function.uncurry (planeSource c P (planeAverage (planeLegendre U T)) (planeQ T)))
      ((volume.restrict (Ioi 0)).prod volume) →
    (∫ y in Ioi (0:ℝ), ∫ p, deriv (planeRow c P y) p *
      ((Real.arsinh (T p y / y) - (T p y - T p 0)/y +
        (Real.arsinh (T p (-y) / y) - (T p (-y) - T p 0)/y))/2)) = 0) := by
  obtain ⟨S,h,_⟩ := plane_coordinates_exist ha hl hsup hm hx hy
  exact ⟨S,h,plane_legendre_iSup h,plane_green_of_coordinates hc hp h he ha
    (by positivity : 0 ≤ 4*(1+D)) hd hl (plane_axis_upper hd h0 hsup hv) hv⟩

end
end P21481
