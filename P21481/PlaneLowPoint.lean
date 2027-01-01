import P21481.PlanePhiSmallDecay
import P21481.PlaneWeight
import P21481.PlaneArsinh
open MeasureTheory
namespace P21481

theorem plane_low_point {c P y C A : ℝ} (hc : 0 < c) (hp : 0 < P) (hy : 0 < y)
    (hs : Real.sqrt (4*c*y) ≤ P) (hC : 0 ≤ C) (ha : 0 < A)
    (p q : ℝ) (hg : |q|/(P*A) ≤ C*((P+|p|)/P)*Real.sqrt ((P+|p|)/P)) :
    ‖(deriv (fun x => planePhi c P x y) p - deriv (planeK (P^2)) p) *
        Real.arsinh (q/y)‖ ≤
      (9696*C*A*Real.sqrt (4*c)/P^2 / Real.sqrt y) * planeWeight P p := by
  let t := (P+|p|)/P
  have ht : 1 ≤ t := (one_le_div hp).mpr (le_add_of_nonneg_right (abs_nonneg _))
  have hroot : Real.sqrt t ≤ t := Real.sqrt_le_iff.mpr ⟨by linarith,by nlinarith⟩
  have hq : |q| ≤ C*t*t*(P*A) := by
    apply (div_le_iff₀ (by positivity : 0 < P*A)).mp
    exact hg.trans (mul_le_mul_of_nonneg_left hroot (mul_nonneg hC (by linarith)))
  have hb := plane_arsinh_le (q/y)
  rw [abs_div,abs_of_pos hy] at hb
  rw [Real.norm_eq_abs,abs_mul]
  apply (mul_le_mul (plane_phi_small_dp hc hy hp hs p)
    (hb.trans (div_le_div_of_nonneg_right hq hy.le)) (abs_nonneg _) (by positivity)).trans
  unfold planeWeight t
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (planeK_lower_bound hp p) (by positivity : 0 ≤ P+|p|))
    (by positivity : 0 ≤ 9696*C*A*Real.sqrt (4*c)/P^2 / Real.sqrt y))
  apply le_of_eq
  rw [Real.sqrt_mul (by positivity : 0 ≤ 4*c)]
  field_simp
  rw [Real.sq_sqrt hy.le]
  ring
end P21481
