import P21481.RankOneDiameterLower
import P21481.PowerUpperOfLog
import P21481.SplitDiameterLogUpper
import P21481.SectionPlaneRotation
open MeasureTheory Set Metric Filter Topology
open scoped ENNReal Pointwise RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]


omit [FiniteDimensional ℝ E] in
theorem plane_rescale_slope {f : E → ℝ} {b : ℝ} (hb : 0 < b)
    {p x : E} (hp : p ∈ slopes univ (b • f) x) : b⁻¹ • p ∈ slopes univ f x := by
  intro z hz
  have h := hp z hz
  simp only [Pi.smul_apply,smul_eq_mul] at h
  rw [real_inner_smul_left,inv_mul_eq_div]
  apply (mul_le_mul_iff_right₀ hb).mp
  rw [mul_add,mul_div_cancel₀ _ hb.ne']
  exact h

theorem plane_transverse_inner (V : Submodule ℝ E) (w : Vᗮ) (hw : ‖w‖ = 1) (y : E) :
    |⟪y,(w:E)⟫| ≤ ‖y - V.starProjection y‖ := by
  have hz := (V.mem_orthogonal (w:E)).mp w.property _ (V.starProjection_apply_mem y)
  have h := abs_real_inner_le_norm (y - V.starProjection y) (w:E)
  rw [inner_sub_left,hz,sub_zero,show ‖(w:E)‖ = 1 from hw,mul_one] at h
  exact h
end P21481
