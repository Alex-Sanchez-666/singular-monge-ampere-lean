import P21481.PlaneKernelEnvelope
open MeasureTheory
namespace P21481

theorem plane_fixed_envelope {q k : ℝ → ℝ} {M B : ℝ}
    (hm : 0 < M) (hb : 0 < B) (hq : ∀ p, |q p| ≤ M*(1+|p|)^2)
    (hk : ∀ p, |k p| ≤ B/(1+|p|)^4) :
    |-(∫ p, k p*q p)| ≤ 4*B*M := by
  obtain ⟨hi,he⟩ := planeWeight_mass (one_pos : (0:ℝ) < 1)
  rw [abs_neg,← Real.norm_eq_abs]
  apply le_trans (norm_integral_le_of_norm_le (hi.const_mul (2*B*M)) ?_)
  · rw [integral_const_mul,he]
    exact le_of_eq (by ring)
  apply Filter.Eventually.of_forall
  intro p
  rw [Real.norm_eq_abs,abs_mul]
  apply (mul_le_mul (hk p) (hq p) (abs_nonneg _) (by positivity)).trans
  unfold planeWeight
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (planeK_lower_bound one_pos p) (by positivity : 0 ≤ 1+|p|))
    (by positivity : 0 ≤ 2*B*M))
  exact le_of_eq (by field_simp)
end P21481
