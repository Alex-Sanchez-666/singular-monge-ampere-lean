import P21481.SchauderKernelFamily
import Mathlib.Analysis.Calculus.ContDiff.RCLike
open MeasureTheory Metric Set Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem schCut_lip : ∃ T : ℝ, 0 ≤ T ∧ ∀ u v : ℝ, |schCut u-schCut v| ≤ T * |u-v| := by
  obtain ⟨T,hT⟩ := ContDiff.lipschitzWith_of_hasCompactSupport schCut.hasCompactSupport
    (schCut.contDiff (n:=1)) one_ne_zero
  exact ⟨T,T.coe_nonneg,fun u v => by simpa only [Real.dist_eq] using hT.dist_le_mul u v⟩

theorem schQuad_delta {B C : E →L[ℝ] E} {a c δ : ℝ}
    (ha : 0 < a) (hc : 0 ≤ c) (hd : 0 ≤ δ)
    (hb : ∀ v, ‖B v‖ ≤ ‖v‖ / a)
    (he : ∀ v, ‖B v - C v‖ ≤ δ * ‖v‖)
    {u v : E} (hu : ‖u‖ ≤ 3) (hv : ‖v‖ ≤ 3) :
    |schQuad c B u - schQuad c C v| ≤ c * (6/a * ‖u-v‖ + 9*δ) := by
  unfold schQuad
  rw [← mul_sub,abs_mul,abs_of_nonneg hc]
  apply mul_le_mul_of_nonneg_left _ hc
  have h₁ := (abs_real_inner_le_norm (B u) (u-v)).trans
    (mul_le_mul_of_nonneg_right ((hb u).trans (div_le_div_of_nonneg_right hu ha.le))
      (norm_nonneg _))
  have h₂ := (abs_real_inner_le_norm (B (u-v)) v).trans
    (mul_le_mul (hb _) hv (norm_nonneg _) (by positivity))
  have h₃ := (abs_real_inner_le_norm (B v-C v) v).trans
    (mul_le_mul ((he v).trans (mul_le_mul_of_nonneg_left hv hd)) hv
      (norm_nonneg _) (by positivity))
  rw [inner_sub_right] at h₁
  rw [map_sub,inner_sub_left] at h₂
  rw [inner_sub_left] at h₃
  rw [abs_le] at h₁ h₂ h₃ ⊢
  simp only [div_eq_mul_inv] at h₁ h₂ ⊢
  constructor <;> linarith only [h₁.1,h₁.2,h₂.1,h₂.2,h₃.1,h₃.2]

end P21481
