import P21481.AnnularDensityBounds
import P21481.ModelRadial
open Set Metric
namespace P21481
variable {E : Type*} [NormedAddCommGroup E]

theorem density_pullback_bounds {K p C : ℝ} (hk : 0 < K) (hp : p ≤ 0) (hc : 0 < C) :
    ∃ a > (0:ℝ), ∃ b > (0:ℝ), ∃ M > (0:ℝ),
      ∀ (D : Set E) (F : E → E), (∀ z ∈ D, ‖F z‖ ∈ Icc (1/2:ℝ) 2) →
      (∀ z ∈ D, ∀ w ∈ D, ‖F z - F w‖ ≤ C * ‖z-w‖) →
      (∀ z ∈ D, a ≤ K*‖F z‖^p ∧ K*‖F z‖^p ≤ b) ∧
      ∀ z ∈ D, ∀ w ∈ D, |K*‖F z‖^p - K*‖F w‖^p| ≤ M * ‖z-w‖ := by
  obtain ⟨a,ha,b,hb,L,hL,h1,h2⟩ := annular_density_bounds hk hp
  refine ⟨a,ha,b,hb,L*C,mul_pos hL hc,?_⟩
  intro D F hF hC
  refine ⟨fun z hz => h1 _ (hF z hz),?_⟩
  intro z hz w hw
  rw [mul_assoc]
  exact (h2 _ (hF z hz) _ (hF w hw)).trans (mul_le_mul_of_nonneg_left
    ((abs_norm_sub_norm_le _ _).trans (hC z hz w hw)) hL.le)

end P21481
