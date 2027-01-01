import P21481.PlaneKernelPDE
import P21481.PlaneKernelDecay
open MeasureTheory Set Filter Topology
namespace P21481
noncomputable section

theorem planeK_uniform {L : ℝ} (hl : 0 < L) (p : ℝ) :
    planeK (L^2) p ≤ 4/L := by
  refine (planeK_decay hl p).trans ?_
  have h := pow_le_pow_left₀ hl.le (le_add_of_nonneg_right (abs_nonneg p) (a:=L)) 3
  field_simp
  linarith only [h]

theorem planeK_height_uniform {c y t : ℝ} (hc : 0 < c) (hy : 0 < y) (ht : y/2 < t) (p : ℝ) :
    ‖deriv (fun z => planeK (4*c*z) p) t‖ ≤ 4/Real.sqrt (4*c*(y/2))/(y/2) := by
  have ht' : 0 < t := by linarith
  have h := planeK_height_bound hc ht' p
  rw [abs_mul,abs_of_pos ht',← Real.norm_eq_abs] at h
  have hp : 0 < 4*c*t := by positivity
  have hh := planeK_uniform (Real.sqrt_pos.mpr hp) p
  rw [Real.sq_sqrt hp.le] at hh
  have he := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left ht.le (by positivity : 0 ≤ 4*c))
  rw [le_div_iff₀ (by positivity : 0 < y/2),mul_comm]
  exact (mul_le_mul_of_nonneg_right ht.le (norm_nonneg _)).trans
    (h.trans (hh.trans (div_le_div_of_nonneg_left (by norm_num) (by positivity) he)))

end
end P21481
