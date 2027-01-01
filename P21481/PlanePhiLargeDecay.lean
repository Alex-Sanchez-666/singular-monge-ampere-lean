import P21481.PlaneSourceNear
import P21481.PlanePhiSmallDecay
open MeasureTheory Set Filter Topology
namespace P21481
noncomputable section

variable {U X Y : ℝ × ℝ → ℝ} {T : ℝ → ℝ → ℝ}


theorem plane_phi_large_decay {c y r s : ℝ} (_hc : 0 < c) (_hy : 0 < y)
    (hr : 0 < r) (hs : r ≤ s) (he : s^2 = 4*c*y) (p : ℝ) :
    |deriv (fun x => planePhi c r x y) p| ≤ 4872*s^2/(s+|p|)^4 := by
  have hl := hr.trans_le hs
  have h := planeK_derivative_error hr hs p
  have hd := planeK_dp_decay hl p
  have ht := abs_sub_le (deriv (fun x => planePhi c r x y) p) (deriv (planeK (s^2)) p) 0
  rw [sub_zero,sub_zero] at ht
  have hb : 4848*s*r/(s+|p|)^4 ≤ 4848*s*s/(s+|p|)^4 :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hs (by positivity)) (by positivity)
  unfold planePhi at *
  rw [← he] at ht ⊢
  refine (ht.trans (add_le_add (h.trans hb) hd)).trans_eq ?_
  ring

end
end P21481
