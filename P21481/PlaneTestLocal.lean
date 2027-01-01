import P21481.PlanePhiLocal
import P21481.PlaneDivergence
open MeasureTheory Set Filter Topology
namespace P21481
noncomputable section

theorem planeTest_local {c P y M : ℝ} (hc : 0 < c) (hp : 1 < P) (hy : 0 < y)
    (hm : P ≤ M) (hs : Real.sqrt (4*c*y) ≤ M) (p : ℝ) :
    |planeRow c P y p| + y * |deriv (planeTest c P p) y| ≤ 9744*M^2/(1+|p|)^3 ∧
    |deriv (planeRow c P y) p| ≤ 9744*M^2/(1+|p|)^4 := by
  obtain ⟨h1,h2⟩ := planePhi_local hc hy hp.le hm hs p
  obtain ⟨h3,h4⟩ := planePhi_local hc hy le_rfl (hp.le.trans hm) hs p
  have hp' := zero_lt_one.trans hp
  constructor
  · unfold planeRow planeTest
    rw [Pi.sub_apply,deriv_sub (planePhi_dy hc hy hp' p).differentiableAt
      (planePhi_dy hc hy one_pos p).differentiableAt]
    refine (add_le_add (abs_sub _ _) (mul_le_mul_of_nonneg_left (abs_sub _ _) hy.le)).trans ?_
    rw [mul_add,add_add_add_comm]
    refine (add_le_add h1 h3).trans ?_
    rw [← add_div]
    exact div_le_div_of_nonneg_right (by nlinarith [sq_nonneg M]) (by positivity)
  change |deriv ((fun x => planePhi c P x y) - (fun x => planePhi c 1 x y)) p| ≤ _
  rw [deriv_sub (planePhi_dp hc hy hp' p) (planePhi_dp hc hy one_pos p)]
  exact ((abs_sub _ _).trans (add_le_add h2 h4)).trans_eq (by ring)

end
end P21481
