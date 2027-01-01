import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Ring
open MeasureTheory
namespace P21481

theorem plane_integral_perturbation {μ : Measure (ℝ × ℝ)} {f g : ℝ × ℝ → ℝ}
    {a b d : ℝ} (hg : Integrable g μ) (hd : Integrable (fun z => f z - g z) μ)
    (hb : |-(∫ z, g z ∂μ) - a| ≤ b) (he : |∫ z, f z - g z ∂μ| ≤ d) :
    Integrable f μ ∧ |-(∫ z, f z ∂μ) - a| ≤ b + d := by
  have hf : Integrable f μ := by
    simpa only [Pi.add_def,sub_add_cancel] using hd.add hg
  rw [integral_sub hf hg] at he
  refine ⟨hf,?_⟩
  rw [show -(∫ z, f z ∂μ) - a =
    (-(∫ z, g z ∂μ) - a) - ((∫ z, f z ∂μ) - (∫ z, g z ∂μ)) by ring]
  exact (abs_sub _ _).trans (add_le_add hb he)
end P21481
