import P21481.PlaneKernelHorizontal
open Set Filter Topology
namespace P21481
noncomputable section

theorem planeK_dp_bound {a : ℝ} (ha : 0 < a) (p : ℝ) :
    ‖deriv (planeK a) p‖ ≤ 3/(2*a) := by
  let r := Real.sqrt (p^2+a)
  have hr : 0 < r := by unfold r; positivity
  have he : r^2 = p^2+a := Real.sq_sqrt (by positivity)
  have hx : |p| ≤ r := by
    have h := Real.sqrt_le_sqrt (le_add_of_nonneg_right ha.le (a:=p^2))
    rwa [Real.sqrt_sq_eq_abs] at h
  have h2 : a^2 ≤ (r^2)^2 := pow_le_pow_left₀ ha.le (by rw [he]; linarith [sq_nonneg p]) _
  rw [(planeK_dp ha p).deriv,Real.norm_eq_abs,abs_div,abs_mul,abs_mul,
    abs_of_pos ha,abs_of_pos (by positivity : 0 < 2*Real.sqrt (p^2+a)^5),abs_neg,abs_of_pos (by norm_num : (0:ℝ)<3)]
  change 3*a*|p|/(2*r^5) ≤ _
  field_simp
  have h := mul_le_mul h2 hx (abs_nonneg p) (sq_nonneg _)
  nlinarith only [h]

end
end P21481
