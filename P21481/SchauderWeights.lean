import P21481.SchauderUnit
import P21481.UnitMollifier
open MeasureTheory Metric Set Filter Topology
namespace P21481
variable {E F : Type*}  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [MeasurableSpace E] (μ : Measure E) {H : E → F} {f g : E → ℝ}

/-- Cancellation of the common mass lets the comparison depend only
on oscillation of H over the union of the two supports. -/
theorem schauder_compare_weights (hf : Integrable f μ) (hg : Integrable g μ)
    (hm : (∫ w, f w ∂μ) = ∫ w, g w ∂μ)
    (hi : Integrable (fun w => f w • H w) μ)
    (hj : Integrable (fun w => g w • H w) μ)
    (p : F) {D : ℝ} (hd : ∀ w, f w ≠ g w → ‖H w - p‖ ≤ D) :
    ‖(∫ w, f w • H w ∂μ) - ∫ w, g w • H w ∂μ‖ ≤
      (∫ w, |f w - g w| ∂μ) * D := by
  have he : (∫ w, f w • H w ∂μ) - (∫ w, g w • H w ∂μ) =
      ∫ w, (f w - g w) • (H w - p) ∂μ := by
    have hz : (∫ w, (f w - g w) • p ∂μ) = 0 := by
      rw [integral_smul_const,integral_sub hf hg,hm,sub_self,zero_smul]
    have hk : Integrable (fun w => (f w - g w) • H w) μ := by
      simp_rw [sub_smul]
      exact hi.sub hj
    simp_rw [smul_sub]
    have hp : Integrable (fun w => (f w - g w) • p) μ := (hf.sub hg).smul_const p
    rw [integral_sub hk hp,hz,sub_zero]
    simp_rw [sub_smul]
    rw [integral_sub hi hj]
  rw [he,← integral_mul_const]
  refine norm_integral_le_of_norm_le ((hf.sub hg).abs.mul_const D) ?_
  filter_upwards with w
  simp only [norm_smul,Real.norm_eq_abs]
  by_cases h : f w = g w
  · simp [h]
  exact mul_le_mul_of_nonneg_left (hd w h) (abs_nonneg _)
end P21481
