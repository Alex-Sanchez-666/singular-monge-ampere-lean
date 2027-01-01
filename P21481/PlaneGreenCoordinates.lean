import P21481.PlaneTransformedEquation
import P21481.PlaneLegendreMeasurable
import P21481.PlaneMaximizerGrowth
import P21481.PlaneVerticalGrowth
open MeasureTheory Set Filter Topology
namespace P21481
noncomputable section

variable {U X Y : ℝ × ℝ → ℝ} {T : ℝ → ℝ → ℝ}

/-- Green cancellation from the classical coordinate equation and axis estimates. -/
theorem plane_green_of_coordinates {c P A B D : ℝ} (hc : 0 < c) (hp : 1 < P)
    (h : PlaneCoordinates U X Y T) (he : PlaneHessian c X Y)
    (ha : 0 ≤ A) (hb : 0 ≤ B) (hd : 0 ≤ D)
    (hl : ∀ x : ℝ, |x| * Real.sqrt |x| ≤ A*(1+2*U (x/2,0)))
    (hu : ∀ y : ℝ, U (0,y)+U (0,-y) ≤ B*(1+y^2))
    (hv : ∀ x y : ℝ, |Y (x,y)|^8 ≤ D*(1+|x|+|y|))
    (hi : ∀ a > 0, ∀ b ≥ a, ∀ R ≥ (0:ℝ), PlaneBoxIntegrable c P
      (planeAverage (planeLegendre U T)) (planeQ T) a b (-R) R)
    (hs : Integrable (Function.uncurry (planeSource c P (planeAverage (planeLegendre U T)) (planeQ T)))
      ((volume.restrict (Ioi 0)).prod volume)) :
    (∫ y in Ioi (0:ℝ), ∫ p, deriv (planeRow c P y) p *
      ((Real.arsinh (T p y / y) - (T p y - T p 0)/y +
        (Real.arsinh (T p (-y) / y) - (T p (-y) - T p 0)/y))/2)) = 0 := by
  obtain ⟨K,hk,ht⟩ := plane_maximizer_growth h ha hb hl hu
  obtain ⟨C,hC,hY⟩ := plane_vertical_growth hc hk hd ht hv
  have hz (p : ℝ) : ContinuousAt (deriv (planeLegendre U T p)) 0 := by
    have hcont : Continuous (deriv (planeLegendre U T p)) :=
      (plane_legendre_vertical_continuous h).comp (continuous_const.prodMk continuous_id')
    exact hcont.continuousAt
  have hh := plane_green_of_equation hc hp hC
    (fun p y => (plane_legendre_dy h p y).differentiableAt) hz
    (fun y => (plane_legendre_measurable h y).1) (fun y => (plane_legendre_measurable h y).2)
    (plane_legendre_vertical_growth h hY) (plane_transformed_equation h he)
    (planeQ_growth (plane_horizontal_growth hk ht)) hi hs
  refine Eq.trans ?_ hh
  apply setIntegral_congr_fun measurableSet_Ioi
  intro y hy
  exact integral_congr_ae (Eventually.of_forall fun p => (plane_transformed_source h hy p).symm)

end
end P21481
