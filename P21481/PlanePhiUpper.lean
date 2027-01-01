import P21481.PlanePhi
import P21481.PlaneKernelWeighted
import P21481.PlaneKernelHeight
open MeasureTheory Set Filter Topology
namespace P21481
noncomputable section

theorem planePhi_approximation {c y L r : ℝ} (hc : 0 < c) (hy : 0 < y)
    (hr : 0 < r) (hrl : r ≤ L) (he : L^2 = 4*c*y) (p : ℝ) :
    |planePhi c r p y - planeK (L^2) p| ≤ 808*L*r/(L+|p|)^3 ∧
    |2*y*deriv (planePhi c r p) y - planeKD L p| ≤ 808*L*r/(L+|p|)^3 := by
  have hl := hr.trans_le hrl
  constructor
  · rw [planePhi,← he]
    exact planeK_weighted_approximation hr hrl p
  have h := planeK_weighted_error hr hrl (fun x => (planeKD_dp hl x).differentiableAt)
    (planeKD_le hl) (planeKD_dp_relative hl) p
  rw [(planePhi_dy hc hy hr p).deriv,← integral_const_mul]
  simp_rw [← mul_assoc (2*y), mul_assoc (2:ℝ) y (deriv _ y),← planeKD_height hc hy he]
  exact h

/-- Upper-edge cancellation for the Green boundary term. -/
theorem planePhi_upper {c y L P : ℝ} (hc : 0 < c) (hy : 0 < y)
    (hp : 1 < P) (hpl : P ≤ L) (he : L^2 = 4*c*y) (p : ℝ) :
    |planePhi c P p y - planePhi c 1 p y| +
      y * |deriv (planePhi c P p - planePhi c 1 p) y| ≤
      2424*L*P/(L+|p|)^3 := by
  have hp' := zero_lt_one.trans hp
  have hl := hp'.trans_le hpl
  obtain ⟨h1,h2⟩ := planePhi_approximation hc hy hp' hpl he p
  obtain ⟨h3,h4⟩ := planePhi_approximation hc hy one_pos (hp.le.trans hpl) he p
  have h5 : 808*L*1/(L+|p|)^3 ≤ 808*L*P/(L+|p|)^3 :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hp.le (by positivity)) (by positivity)
  rw [deriv_sub (planePhi_dy hc hy hp' p).differentiableAt
    (planePhi_dy hc hy one_pos p).differentiableAt]
  have ht (a b d M : ℝ) (ha : |a-d| ≤ M) (hb : |b-d| ≤ M) : |a-b| ≤ 2*M := by
    rw [abs_le] at ha hb ⊢
    constructor <;> linarith
  have ha := ht _ _ _ _ h1 (h3.trans h5)
  have hb := ht _ _ _ _ h2 (h4.trans h5)
  rw [← mul_sub,abs_mul,abs_of_pos (by positivity : 0 < 2*y)] at hb
  refine (add_le_add ha (show y * |deriv (planePhi c P p) y - deriv (planePhi c 1 p) y| ≤ 808*L*P/(L+|p|)^3 by linarith only [hb])).trans_eq ?_
  ring

end
end P21481
