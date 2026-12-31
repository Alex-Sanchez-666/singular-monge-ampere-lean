import P21481.UpperAnnulusSlopeGap
import Mathlib.Tactic.Module
open Set Metric
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]


theorem hemisphere_reflection_gap {F : E → ℝ} (hc : ConvexOn ℝ univ F) {e : E}
    (hen : ‖e‖ = 1)
    (hd : ∀ x : E, ∀ p ∈ slopes univ F x, 0 ≤ ⟪e,p⟫)
    (h : ∀ x : E, x ≠ 0 → 0 ≤ ⟪e,x⟫ → ∀ p ∈ slopes univ F x, 0 < ⟪e,p⟫) :
    ∃ c > (0:ℝ), ∀ x : E, ‖x‖ = 1 → 0 ≤ ⟪e,x⟫ →
      F (x - (2*⟪e,x⟫) • e) + c * ⟪e,x⟫ ≤ F x := by
  obtain ⟨b,hb,hgap⟩ := upper_annulus_slope_gap hc hen h
  refine ⟨b/2,half_pos hb,?_⟩
  intro x hx ht
  let t := ⟪e,x⟫
  let y := x - (t/2) • e
  let z := x - (2*t) • e
  have ht' : t ≤ 1 := by simpa [hen,hx] using real_inner_le_norm e x
  have hu : ‖(t/2) • e‖ ≤ 1/2 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (div_nonneg ht (by norm_num)),hen]
    linarith
  have hl : 1/2 ≤ ‖y‖ := by
    unfold y
    linarith [norm_sub_norm_le x ((t/2) • e)]
  have hr : ‖y‖ ≤ 2 := by
    unfold y
    linarith [norm_sub_le x ((t/2) • e)]
  have hm : 0 ≤ ⟪e,y⟫ := by
    unfold y t
    rw [inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,hen]
    linarith
  obtain ⟨p,hp⟩ := slopes_nonempty isOpen_univ hc (mem_univ y)
  obtain ⟨q,hq⟩ := slopes_nonempty isOpen_univ hc (mem_univ z)
  have hx' := hp x (mem_univ _)
  have hy' := hq y (mem_univ _)
  rw [show x-y = (t/2) • e by unfold y; abel,real_inner_smul_right,real_inner_comm] at hx'
  rw [show y-z = (3*t/2) • e by unfold y z; module,real_inner_smul_right,real_inner_comm] at hy'
  change F z + b/2 * t ≤ F x
  have ht0 : 0 ≤ t := ht
  linarith [mul_le_mul_of_nonneg_left (hgap y hl hr hm p hp) ht0,
    mul_nonneg ht0 (hd z q hq)]

end P21481
