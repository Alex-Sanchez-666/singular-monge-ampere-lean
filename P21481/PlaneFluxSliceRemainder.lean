import P21481.PlaneFluxRemainder
import P21481.PlaneKernelEnvelope
open MeasureTheory
namespace P21481

theorem plane_flux_slice_remainder {U X Y : ℝ × ℝ → ℝ} {T : ℝ → ℝ → ℝ}
    (h : PlaneCoordinates U X Y T) {L M y : ℝ} (hl : 0 < L) (hm : 0 ≤ M)
    {k : ℝ → ℝ} (hk : Continuous k)
    (hd : ∀ p, |k p| ≤ 4872*L^2/(L+|p|)^4)
    (ht : ∀ p v, |v| = |y| → |T p v/y| ^ 3 ≤ M^2*((L+|p|)/L)^4) :
    let f := fun p => k p*(planeNearFlux T y p - T p 0/y)
    Integrable f ∧ (∫ p, |f p|) ≤ 19488*M/L := by
  intro f
  have hc : Continuous f := hk.mul ((plane_near_continuous h y).sub
    ((h.continuous.comp (continuous_id'.prodMk continuous_const)).div_const y))
  have he (p : ℝ) : ‖f p‖ ≤ 9744*M/L^2*planeWeight L p := by
    let B := max |T p y/y| |T p (-y)/y|
    have hb : 0 ≤ B := (abs_nonneg _).trans (le_max_left _ _)
    have hB : B^3 ≤ M^2*((L+|p|)/L)^4 := by
      unfold B
      rcases le_total |T p y/y| |T p (-y)/y| with hu|hu
      · rw [max_eq_right hu]
        exact ht p _ (abs_neg y)
      rw [max_eq_left hu]
      exact ht p _ rfl
    have hr : Real.sqrt B*B ≤ M*((L+|p|)/L)^2 := by
      apply le_of_sq_le_sq _ (by positivity)
      rw [mul_pow,Real.sq_sqrt hb,mul_pow,← pow_mul]
      exact le_trans (le_of_eq (by ring : B*B^2 = B^3)) hB
    have hu := plane_flux_remainder (T := T) (p := p) (y := y)
      (show |T p y/y| ≤ B from le_max_left _ _) (le_max_right _ _)
    unfold f
    rw [Real.norm_eq_abs,abs_mul]
    apply (mul_le_mul (hd p) (hu.trans hr) (abs_nonneg _) (by positivity)).trans
    unfold planeWeight
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (planeK_lower_bound hl p) (by positivity : 0 ≤ L+|p|))
      (by positivity : 0 ≤ 9744*M/L^2))
    exact le_of_eq (by field_simp; ring)
  obtain ⟨hi,hv⟩ := planeWeight_mass hl
  have hi' := hi.const_mul (9744*M/L^2)
  have hf := hi'.mono' hc.aestronglyMeasurable (Filter.Eventually.of_forall he)
  refine ⟨hf,?_⟩
  simp_rw [← Real.norm_eq_abs]
  apply (integral_mono hf.norm hi' he).trans
  rw [integral_const_mul,hv]
  exact le_of_eq (by field_simp; ring)
end P21481
