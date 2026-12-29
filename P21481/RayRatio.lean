import P21481.RayNorm
open Set Metric
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {e y : E}

theorem rayL_pos (a : ℕ) (hb : 0 < ⟪e,y⟫) : 0 < rayL e a y :=
  div_pos (rayMono_pos hb _ _) hb

theorem rayF_ratio_sq (a : ℕ) (he : ‖e‖ = 1) (hb : 0 < ⟪e,y⟫) :
    (‖rayF e a y‖/rayL e a y)^2 = (a:ℝ)^2+8*((a:ℝ)+2)*rayU e y := by
  have hL := rayL_pos a hb
  rw [div_pow,rayF_sq a he hb,mul_div_cancel_left₀ _ (by positivity)]

theorem rayF_ratio_bounds (a : ℕ) (he : ‖e‖ = 1) (hb : 0 < ⟪e,y⟫) :
    (a:ℝ) ≤ ‖rayF e a y‖/rayL e a y ∧ ‖rayF e a y‖/rayL e a y ≤ (a:ℝ)+4 := by
  have hL := rayL_pos a hb
  have hr := rayF_ratio_sq a he hb
  obtain ⟨hu,hu'⟩ := rayU_bounds he hb
  have hn : 0 ≤ ‖rayF e a y‖/rayL e a y := by positivity
  constructor
  · nlinarith [show 0 ≤ 8*((a:ℝ)+2)*rayU e y by positivity]
  · nlinarith [mul_le_mul_of_nonneg_left hu' (by positivity : 0 ≤ 8*((a:ℝ)+2))]
end P21481
