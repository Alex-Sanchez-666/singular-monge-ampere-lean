import P21481.PlanePairIntegrable
import P21481.PlaneTraceGrowth
import P21481.PlaneVerticalShell
import P21481.PlaneAxisWeaken
open MeasureTheory Set Filter Topology
namespace P21481
noncomputable section

variable {U X Y : ℝ × ℝ → ℝ} {T : ℝ → ℝ → ℝ}

theorem plane_green_with_growth {c P A D : ℝ} (hc : 0 < c) (hp : 1 < P)
    (h0 : U (0,0) = 0) (he : PlaneHessian c X Y)
    (hxx : ∀ x y : ℝ, y ≠ 0 → ContinuousAt (PlaneXX X) (x,y))
    (ha : 0 ≤ A) (hd : 0 ≤ D)
    (hu : ∀ x : ℝ, 0 ≤ U (x,0))
    (hl : ∀ x : ℝ, |x|^5 ≤ A*(1+2*U (x/2,0))^3)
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
  have ha' : 0 ≤ 1+A := by positivity
  have hl' := plane_axis_weaken ha hu hl
  obtain ⟨S,h,hs,hg⟩ := plane_green_classical hc hp h0 he hxx ha' hd hl' hsup hm hx hy hv
  have hb : 0 ≤ 4*(1+D) := by positivity
  obtain ⟨K,hk,ht⟩ := plane_maximizer_growth h ha' hb hl' (plane_axis_upper hd h0 hsup hv)
  obtain ⟨B,hB,hY⟩ := plane_vertical_growth hc hk hd ht hv
  let C := 1+27*A + B*Real.sqrt (3+Real.sqrt (4*c))
  have hC : 1 ≤ C := by
    unfold C
    exact le_add_of_le_of_nonneg (by linarith) (by positivity)
  have hn (t : ℝ) (ht : 1 ≤ t) (q : ℝ) (hq : |q| ≤ 2*t^4) :
      |S q 0| ≤ C*t^6 := by
    apply (plane_trace_growth h h0 ha hl t ht q hq).trans
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (by positivity)
  have hm' (t : ℝ) (ht : 1 ≤ t) (q u : ℝ) (hq : |q| ≤ 2*t^4) (hu : |u| ≤ (t^4)^2) :
      |Y (S q u,u)| ≤ C*t^2 := by
    apply (plane_vertical_shell hc hB hY t ht q u hq hu).trans
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (by positivity)
  have hi := plane_pair_integrable h hc hp hC hn hm'
  exact ⟨S,h,hs,hi,hg hi⟩

end
end P21481
