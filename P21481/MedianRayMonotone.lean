import P21481.MedianZoom
import P21481.TargetSupport
open MeasureTheory Set Metric Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [FiniteDimensional ℝ E] {u : E → ℝ} {d : ℕ}

theorem median_ray_monotone
    (hq : ∀ x ∈ ball (0:E) 1, slopes (ball 0 1) u x = {gradient u x})
    {a r : ℝ} (ha : 0 < a) (hr : 0 < r) {x : E} (hx : x ∈ ball (0:E) 1)
    (hl : a*r < ‖x‖) :
    let e := ‖x‖⁻¹ • x
    ⟪medianZoom d u a (r • e),e⟫ ≤
      ‖(a^((d:ℝ)⁻¹))⁻¹ • (gradient u x - gradient u 0)‖ := by
  intro e
  have hp := (mul_pos ha hr).trans hl
  have he : ‖e‖ = 1 := norm_smul_inv_norm (norm_pos_iff.mp hp)
  have ht : a • r • e ∈ ball (0:E) 1 := by
    rw [mem_ball_zero_iff,smul_smul,norm_smul,Real.norm_of_nonneg (mul_pos ha hr).le,he,mul_one]
    exact hl.trans (mem_ball_zero_iff.mp hx)
  have hs (z : E) (hz : z ∈ ball (0:E) 1) : gradient u z ∈ slopes (ball 0 1) u z := by
    rw [hq _ hz]; exact mem_singleton _
  have hm := monotone_slopes ht hx (hs _ ht) (hs _ hx)
  have heq : x-a • r • e = (‖x‖-a*r) • e := by
    rw [sub_smul,smul_smul a r]
    exact congrArg (fun z => z - (a*r) • e) (smul_inv_smul₀ hp.ne' x).symm
  rw [heq] at hm
  simp only [real_inner_smul_right] at hm
  have hh := le_of_mul_le_mul_left hm (sub_pos.mpr hl)
  apply le_trans _ ((real_inner_le_norm ((a^((d:ℝ)⁻¹))⁻¹ • (gradient u x - gradient u 0)) e).trans_eq (by rw [he,mul_one]))
  rw [medianZoom,real_inner_smul_left,real_inner_smul_left,inner_sub_left,inner_sub_left]
  exact mul_le_mul_of_nonneg_left (sub_le_sub hh le_rfl) (by positivity)
end P21481
