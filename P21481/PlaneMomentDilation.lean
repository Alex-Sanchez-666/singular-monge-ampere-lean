import P21481.PlaneSlopeMoment
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
open MeasureTheory
namespace P21481

theorem plane_moment_dilation {P : ℝ} (hp : 0 < P) (q : ℝ → ℝ) (R : ℝ) :
    planeA (fun u => q (P*u)/R) 1 = P/R*planeA q P := by
  have hd (u : ℝ) : deriv (planeK (1^2)) u = P^2 * deriv (planeK (P^2)) (P*u) := by
    rw [(planeK_dp (pow_pos one_pos 2) u).deriv,(planeK_dp (pow_pos hp 2) (P*u)).deriv,
      show (P*u)^2+P^2 = P^2*(u^2+1^2) by ring,Real.sqrt_mul (sq_nonneg P),Real.sqrt_sq hp.le]
    field_simp
  let f := fun p => deriv (planeK (P^2)) p * q p
  have he : (fun u => deriv (planeK (1^2)) u * (q (P*u)/R)) =
      fun u => P^2/R * f (P*u) := by
    funext u
    unfold f
    rw [hd]
    ring
  unfold planeA
  rw [he,integral_const_mul,Measure.integral_comp_mul_left,
    abs_of_pos (inv_pos.mpr hp),smul_eq_mul]
  unfold f
  rw [show P^2/R*(P⁻¹*(∫ p, deriv (planeK (P^2)) p * q p)) =
      P/R*(∫ p, deriv (planeK (P^2)) p * q p) by
        rw [← mul_assoc,div_mul_eq_mul_div,show P^2*P⁻¹ = P by field_simp]]
  ring
end P21481
