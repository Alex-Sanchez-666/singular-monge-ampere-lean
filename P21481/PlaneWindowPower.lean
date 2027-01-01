import P21481.PlaneLowSlopeWindow
namespace P21481

theorem plane_window_power {P K t p v x : ℝ} (hp : 1 ≤ P) (hk : 0 ≤ K)
    (ht : 1 ≤ t) (hb : |p| ≤ 2*(t*P)) (hv : |v| ≤ P^2)
    (hx : |x| ≤ K*(1+|p|+|v|)^2) :
    1+|x|+|v| ≤ (1+K)*16*t^2*P^4 := by
  have h1 : 1 ≤ 1+|p|+|v| := by linarith [abs_nonneg p,abs_nonneg v]
  have h2 : 1+|p|+|v| ≤ 4*t*P^2 := by
    have h3 := le_mul_of_one_le_left (sq_nonneg P) ht
    have h4 := mul_le_mul_of_nonneg_left (show P ≤ P^2 by nlinarith) (zero_le_one.trans ht)
    nlinarith
  calc
    _ ≤ (1+K)*(1+|p|+|v|)^2 := by
      rw [add_mul,one_mul]
      nlinarith only [hx,h1,abs_nonneg p]
    _ ≤ (1+K)*(4*t*P^2)^2 := by gcongr
    _ = _ := by ring
end P21481
