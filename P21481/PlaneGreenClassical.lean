import P21481.PlaneBoxRegularity
open MeasureTheory Set Filter Topology
namespace P21481
noncomputable section

variable {U X Y : ℝ × ℝ → ℝ} {T : ℝ → ℝ → ℝ}

theorem plane_green_classical {c P A D : ℝ} (hc : 0 < c) (hp : 1 < P)
    (h0 : U (0,0) = 0) (he : PlaneHessian c X Y)
    (hxx : ∀ x y : ℝ, y ≠ 0 → ContinuousAt (PlaneXX X) (x,y))
    (ha : 0 ≤ A) (hd : 0 ≤ D)
    (hl : ∀ x : ℝ, |x| * Real.sqrt |x| ≤ A*(1+2*U (x/2,0)))
    (hsup : ∀ x y u v, U (x,y) + X (x,y)*(u-x) + Y (x,y)*(v-y) ≤ U (u,v))
    (hm : ∀ x t y : ℝ, x<t → 2*U ((x+t)/2,y) < U (x,y)+U (t,y))
    (hx : Continuous X) (hy : Continuous Y)
    (hv : ∀ x y : ℝ, |Y (x,y)|^8 ≤ D*(1+|x|+|y|)) :
    ∃ T, PlaneCoordinates U X Y T ∧
    (∀ p y, planeLegendre U T p y = ⨆ x : ℝ, p*x - U (x,y)) ∧
    (Integrable (Function.uncurry (planeSource c P (planeAverage (planeLegendre U T)) (planeQ T)))
      ((volume.restrict (Ioi 0)).prod volume) →
    (∫ y in Ioi (0:ℝ), ∫ p, deriv (planeRow c P y) p *
      ((Real.arsinh (T p y / y) - (T p y - T p 0)/y +
        (Real.arsinh (T p (-y) / y) - (T p (-y) - T p 0)/y))/2)) = 0) := by
  obtain ⟨S,h,hs,hg⟩ := plane_green_normalized hc hp h0 he ha hd hl hsup hm hx hy hv
  exact ⟨S,h,hs,hg (fun _ ha _ _ _ _ => plane_box_integrable hc hp h hx he hxx ha)⟩

end
end P21481
