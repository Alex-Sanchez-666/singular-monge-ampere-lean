import P21481.VolumeFactor
open scoped ENNReal
namespace P21481

theorem mass_ratio {c C F w : ℝ} (hc : 0 < c) (hC : 0 < C) (hF : 0 < F)
    (hw : 0 ≤ w) {A B P Q : ℝ≥0∞}
    (ha : ENNReal.ofReal c * P ≤ ENNReal.ofReal F * A)
    (hb : ENNReal.ofReal F * B ≤ ENNReal.ofReal C * Q)
    (hr : ENNReal.ofReal w * Q ≤ P) :
    ENNReal.ofReal (c*w/C) * B ≤ A := by
  have H := (mul_le_mul_of_nonneg_left hr (bot_le : (0:ℝ≥0∞) ≤ ENNReal.ofReal c)).trans ha
  have h := mul_le_mul_of_nonneg_left H (bot_le : (0:ℝ≥0∞) ≤ ENNReal.ofReal F⁻¹)
  rw [← mul_assoc,← mul_assoc,← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity),← mul_assoc (ENNReal.ofReal F⁻¹),
    ← ENNReal.ofReal_mul (by positivity),inv_mul_cancel₀ hF.ne',ENNReal.ofReal_one,one_mul] at h
  apply le_trans _ h
  have H' := mul_le_mul_of_nonneg_left hb
    (bot_le : (0:ℝ≥0∞) ≤ ENNReal.ofReal (F⁻¹*c*w/C))
  rw [← mul_assoc,← ENNReal.ofReal_mul (by positivity),← mul_assoc,
    ← ENNReal.ofReal_mul (by positivity),div_mul_cancel₀ _ hC.ne',
    show F⁻¹*c*w/C*F = c*w/C by field_simp] at H'
  exact H'
end P21481
