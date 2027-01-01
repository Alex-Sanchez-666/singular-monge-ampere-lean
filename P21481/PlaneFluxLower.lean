import P21481.PlaneFlux
import P21481.PlaneWeight
open MeasureTheory Set Filter Topology
namespace P21481
noncomputable section

theorem planeTest_lower {c P y : ℝ} (hc : 0 < c) (hp : 1 < P) (hy : 0 < y)
    (hs : Real.sqrt (4*c*y) ≤ 1) (p : ℝ) :
    |planeTest c P p y| + y * |deriv (planeTest c P p) y| ≤
      (3248*(P^2+1)) * planeK (1^2) p := by
  have hp' := zero_lt_one.trans hp
  have h1 := planePhi_lower hc hy hp' (hs.trans hp.le) p
  have h2 := planePhi_lower hc hy one_pos hs p
  have h3 := planeK_lower_bound one_pos p
  have h4 := div_le_div_of_nonneg_left (by positivity : 0 ≤ 1624*P^2)
    (by positivity : 0 < (1+|p|)^3)
    (pow_le_pow_left₀ (by positivity) (by linarith : 1+|p| ≤ P+|p|) 3)
  unfold planeTest
  rw [Pi.sub_apply,deriv_sub (planePhi_dy hc hy hp' p).differentiableAt
    (planePhi_dy hc hy one_pos p).differentiableAt]
  refine (add_le_add (abs_sub _ _) (mul_le_mul_of_nonneg_left (abs_sub _ _) hy.le)).trans ?_
  rw [mul_add,add_add_add_comm]
  refine (add_le_add (h1.trans h4) h2).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ 3248*(P^2+1)))
  exact le_of_eq (by field_simp; ring)

theorem planeFlux_lower_le {c P y : ℝ} (hc : 0 < c) (hp : 1 < P) (hy : 0 < y)
    (hs : Real.sqrt (4*c*y) ≤ 1) (B : ℝ → ℝ → ℝ) (p : ℝ) :
    ‖planeFlux c P B p y‖ ≤ (3248*(P^2+1)) * planeK (1^2) p * planeTrace B p y :=
  (planeFlux_le c P B p hy).trans (mul_le_mul_of_nonneg_right
    (planeTest_lower hc hp hy hs p) (planeTrace_nonneg _ _ _))

end
end P21481
