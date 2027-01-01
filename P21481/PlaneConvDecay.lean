import P21481.PlaneKernelDerivativeError
import P21481.PlanePhiLower
import P21481.PlanePhiUpper
open MeasureTheory Set Filter Topology
namespace P21481
noncomputable section

theorem planeK_dp_decay {L : ℝ} (hl : 0 < L) (p : ℝ) :
    |deriv (planeK (L^2)) p| ≤ 24*L^2/(L+|p|)^4 := by
  have ha := planeKD_le hl p
  unfold planeKD at ha
  have hb : |p| * |deriv (planeK (L^2)) p| ≤ 3 * planeK (L^2) p := by
    rw [← abs_mul,abs_le]
    rw [abs_le] at ha
    constructor <;> linarith [planeK_pos (pow_pos hl 2) p]
  have hc := planeK_dp_relative hl p
  rw [Real.norm_eq_abs] at hc
  apply (mul_le_mul_iff_right₀ (by positivity : 0 < L+|p|)).mp
  rw [add_mul]
  refine (add_le_add hc hb).trans ?_
  refine le_trans (add_le_add (mul_le_mul_of_nonneg_left (planeK_decay hl p) (by norm_num : (0:ℝ) ≤ 3))
    (mul_le_mul_of_nonneg_left (planeK_decay hl p) (by norm_num : (0:ℝ) ≤ 3))) ?_
  exact le_of_eq (by field_simp; ring)

theorem plane_conv_decay {L r : ℝ} (hr : 0 < r) (hrl : r ≤ L) (p : ℝ) :
    let f := fun x => ∫ q, planeK (L^2) (x-q) * planeK (r^2) q
    |f p| ≤ 812*L^2/(L+|p|)^3 ∧ |deriv f p| ≤ 4872*L^2/(L+|p|)^4 := by
  intro f
  have hl := hr.trans_le hrl
  have ht (x y a b : ℝ) (h : |x-y| ≤ a) (h' : |y| ≤ b) : |x| ≤ a+b :=
    (show |x| ≤ |x-y| + |y| by simpa using abs_add_le (x-y) y).trans (add_le_add h h')
  constructor
  · have h := planeK_decay hl p
    rw [← abs_of_pos (planeK_pos (pow_pos hl 2) p)] at h
    refine (ht _ _ _ _ (planeK_weighted_approximation hr hrl p) h).trans ?_
    rw [← add_div]
    exact div_le_div_of_nonneg_right (by nlinarith [mul_le_mul_of_nonneg_left hrl hl.le]) (by positivity)
  refine (ht _ _ _ _ (planeK_derivative_error hr hrl p) (planeK_dp_decay hl p)).trans ?_
  rw [← add_div]
  exact div_le_div_of_nonneg_right (by nlinarith [mul_le_mul_of_nonneg_left hrl hl.le]) (by positivity)

end
end P21481
