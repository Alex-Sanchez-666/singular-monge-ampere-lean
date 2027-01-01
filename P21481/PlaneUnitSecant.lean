import P21481.PlaneSectionProfile
import P21481.PlaneAxialSection
open Set Metric Filter Topology Real
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {f : E → ℝ}

theorem plane_unit_secant {F : ℝ → ℝ → ℝ} {q : ℝ → ℝ}
    (hl : ∀ s, Tendsto (fun t => F t s) atTop (𝓝 (s^2)))
    (hs : ∀ᶠ t in atTop, ∀ s, F t 1 + (s-1)*q t ≤ F t s) :
    Tendsto q atTop (𝓝 2) := by
  refine tendsto_order.2 ⟨fun a ha => ?_,fun a ha => ?_⟩
  · have h := ((hl (a/2)).sub (hl 1)).eventually
      (gt_mem_nhds (show (a/2)^2-1^2 < (a/2-1)*a by nlinarith [sq_pos_of_ne_zero (ne_of_lt (sub_neg.mpr ha))]))
    filter_upwards [h,hs] with t ht he
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ 1-a/2 by linarith)
    change F t (a/2)-F t 1 < _ at ht
    linarith [he (a/2)]
  have h := ((hl (a/2)).sub (hl 1)).eventually
    (gt_mem_nhds (show (a/2)^2-1^2 < (a/2-1)*a by nlinarith [sq_pos_of_ne_zero (ne_of_gt (sub_pos.mpr ha))]))
  filter_upwards [h,hs] with t ht he
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ a/2-1 by linarith)
  change F t (a/2)-F t 1 < _ at ht
  linarith [he (a/2)]
end P21481
