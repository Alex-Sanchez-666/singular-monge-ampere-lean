import P21481.PlaneConvDecay
import P21481.PlaneWeight
open MeasureTheory
namespace P21481

theorem plane_kernel_envelope {P M : ℝ} (hp : 0 < P) (hm : 0 ≤ M)
    {f : ℝ → ℝ} (hf : AEStronglyMeasurable f volume)
    (hb : ∀ p : ℝ, |f p| ≤ M*((P+|p|)/P)^2) :
    Integrable (fun p => deriv (planeK (P^2)) p * f p) ∧
    |∫ p, deriv (planeK (P^2)) p * f p| ≤ 96*M/P := by
  have h (p : ℝ) : ‖deriv (planeK (P^2)) p * f p‖ ≤ (48*M/P^2)*planeWeight P p := by
    rw [Real.norm_eq_abs,abs_mul]
    apply (mul_le_mul (planeK_dp_decay hp p) (hb p) (abs_nonneg _) (by positivity)).trans
    unfold planeWeight
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (planeK_lower_bound hp p) (by positivity : 0 ≤ P+|p|))
      (by positivity : 0 ≤ 48*M/P^2))
    exact le_of_eq (by field_simp; ring)
  obtain ⟨hi,hv⟩ := planeWeight_mass hp
  have hd := hi.const_mul (48*M/P^2)
  refine ⟨hd.mono' ((measurable_deriv _).aestronglyMeasurable.mul hf)
    (Filter.Eventually.of_forall h),?_⟩
  rw [← Real.norm_eq_abs]
  have hl := norm_integral_le_of_norm_le hd (Filter.Eventually.of_forall h)
  rw [integral_const_mul,hv] at hl
  exact hl.trans_eq (by field_simp; ring)
end P21481
