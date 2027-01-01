import P21481.MedianVagueLimit
import Mathlib.MeasureTheory.Function.ContinuousMapDense
open MeasureTheory Set Filter Topology
namespace P21481
variable {E : Type*} [TopologicalSpace E] [MeasurableSpace E] {μ : Measure E}
theorem median_pair_integrable {p f : E → ℝ} {C : ℝ} (hp : AEMeasurable p μ)
    (hf : Integrable f μ) (hb : ∀ᵐ x ∂μ, x ∈ tsupport f → ‖p x‖ ≤ C) :
    Integrable (fun x => p x * f x) μ := by
  apply (hf.norm.const_mul C).mono' (hp.mul hf.aemeasurable).aestronglyMeasurable
  filter_upwards [hb] with x hx
  by_cases hz : f x = 0
  · simp [hz]
  rw [Pi.mul_apply,norm_mul]
  exact mul_le_mul_of_nonneg_right (hx (subset_closure hz)) (norm_nonneg _)

theorem median_pair_error {p f g : E → ℝ} {C : ℝ} (hp : AEMeasurable p μ)
    (hf : Integrable f μ) (hg : Integrable g μ)
    (hb : ∀ᵐ x ∂μ, x ∈ tsupport f ∪ tsupport g → ‖p x‖ ≤ C) :
    ‖(∫ x, p x * f x ∂μ) - ∫ x, p x * g x ∂μ‖ ≤ C * ∫ x, ‖f x - g x‖ ∂μ := by
  have h1 := median_pair_integrable hp hf (hb.mono fun _ hx h => hx (.inl h))
  have h2 := median_pair_integrable hp hg (hb.mono fun _ hx h => hx (.inr h))
  rw [← integral_sub h1 h2,← integral_const_mul]
  refine (norm_integral_le_integral_norm _).trans
    (integral_mono_ae (h1.sub h2).norm ((hf.sub hg).norm.const_mul C) ?_)
  filter_upwards [hb] with x hx
  change ‖p x * f x - p x * g x‖ ≤ C * ‖f x - g x‖
  rw [← mul_sub,norm_mul]
  by_cases h : x ∈ tsupport f ∪ tsupport g
  · exact mul_le_mul_of_nonneg_right (hx h) (norm_nonneg _)
  have he : f x = 0 := by by_contra hn; exact h (.inl (subset_closure hn))
  have he' : g x = 0 := by by_contra hn; exact h (.inr (subset_closure hn))
  simp [he,he']
end P21481
