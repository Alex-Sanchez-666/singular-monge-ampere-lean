import P21481.PlaneLogShift
import P21481.PlaneLogEnvelope
import P21481.PlaneKernelEnvelope
import P21481.PlaneArsinhIntegral
open MeasureTheory Set
namespace P21481

theorem plane_log_weighted {P B Y C : ℝ} (hp : 0 < P) (hb : 0 < B) (hy : B ≤ Y)
    (hc : 1 ≤ C) {q : ℝ → ℝ} (hq : Measurable q)
    (hg : ∀ p, |q p|/B ≤ C*((P+|p|)/P)*Real.sqrt ((P+|p|)/P)) :
    Integrable (fun p => deriv (planeK (P^2)) p *
      (planeHeightPrimitive (q p) Y - q p * Real.log (Y/B))) ∧
    |∫ p, deriv (planeK (P^2)) p *
      (planeHeightPrimitive (q p) Y - q p * Real.log (Y/B))| ≤
        96*((1+C*(C+8))*B)/P := by
  have hc' : 0 < C := by linarith
  refine plane_kernel_envelope hp (by positivity) ?_ ?_
  · apply Measurable.aestronglyMeasurable
    unfold planeHeightPrimitive
    exact (measurable_const.mul (Real.continuous_arsinh.measurable.comp
      (hq.div_const Y)) |>.add (hq.mul (Real.continuous_arsinh.measurable.comp
        (measurable_const.div (continuous_abs.measurable.comp hq))))).sub (hq.mul_const _)
  intro p
  have ht : 1 ≤ (P+|p|)/P := (one_le_div hp).mpr (le_add_of_nonneg_right (abs_nonneg _))
  have he := plane_log_envelope (by positivity : 0 ≤ |q p|/B) hc ht (hg p)
  apply (plane_log_shift hb hy).trans
  apply le_trans _ (le_of_eq (show (1+C*(C+8))*((P+|p|)/P)^2*B =
    (1+C*(C+8))*B*((P+|p|)/P)^2 by ring))
  apply (div_le_iff₀ hb).mp
  rw [add_div,mul_div_assoc 4,mul_div_right_comm |q p|]
  exact he
end P21481
