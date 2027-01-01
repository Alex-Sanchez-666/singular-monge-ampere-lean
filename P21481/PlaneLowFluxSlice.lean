import P21481.PlaneWindowWeighted
import P21481.PlaneNearL1
open MeasureTheory Set
namespace P21481

theorem plane_low_flux_slice {U X Y : ℝ × ℝ → ℝ} {T : ℝ → ℝ → ℝ}
    (h : PlaneCoordinates U X Y T) {c P y A C : ℝ}
    (hc : 0 < c) (hp : 0 < P) (hy : 0 < y) (ha : 0 < A) (hC : 0 ≤ C)
    (hs : Real.sqrt (4*c*y) ≤ P) (hl : Real.sqrt y ≤ P)
    (hn : ∀ t : ℝ, 1 ≤ t → ∀ p : ℝ, |p| ≤ 2*(t*P) → |T p 0| ≤ C*P*A*t^2)
    (hm : ∀ t : ℝ, 1 ≤ t → ∀ p v : ℝ, |p| ≤ 2*(t*P) → |v| ≤ y →
      |Y (T p v,v)| ≤ C*A*t) :
    let f := fun p => deriv (fun x => planePhi c P x y) p *
      (planeNearFlux T y p - Real.arsinh (T p 0/y))
    Integrable f ∧ (∫ p, ‖f p‖) ≤ (2494464*C*A/P)/Real.sqrt y := by
  intro f
  have ht : Continuous (fun p => T p 0) :=
    h.continuous.comp (continuous_id'.prodMk continuous_const)
  have hg := (plane_near_continuous h y).sub (Real.continuous_arsinh.comp (ht.div_const y))
  have hs' := Real.sqrt_pos.mpr hy
  rw [show 2494464*C*A/P/Real.sqrt y = 155904*(16*C*P*A/Real.sqrt y)/P^2 by
    field_simp; ring]
  apply plane_window_weighted hc hy hp hs (by positivity) hg
  intro t h1
  have hsl := hl.trans (le_mul_of_one_le_left hp.le h1)
  have hm' (p v : ℝ) (hp' : |p| ≤ 2*(t*P)) (hv : |v| ≤ (Real.sqrt y)^2) :
      |Y (T p v,v)| ≤ C*A*t := hm t h1 p v hp' (by rwa [Real.sq_sqrt hy.le] at hv)
  have he := (plane_near_L1 h hs' hsl (hn t h1) hm').1
  rw [Real.sq_sqrt hy.le] at he
  exact he.trans_eq (by ring)
end P21481
