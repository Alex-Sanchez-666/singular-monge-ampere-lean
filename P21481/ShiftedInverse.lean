import P21481.PositiveFormInverse
import P21481.JacobianEnergyLimit
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import P21481.HessianKernelLimit
open TopologicalSpace Metric Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [FiniteDimensional ℝ E]

/-- Inverse of the shifted operator when it exists. -/
noncomputable def shiftedInverse (C : E →ₗ[ℝ] E) (δ : ℝ) : E →ₗ[ℝ] E := by
  classical
  exact if h : ∃ L : E →ₗ[ℝ] E, ∀ x, L (C x + δ • x) = x then h.choose else 0

theorem shiftedInverse_apply {C : E →ₗ[ℝ] E} {δ : ℝ} (hd : 0 < δ)
    (hp : ∀ x, 0 ≤ ⟪C x,x⟫) (v : E) : shiftedInverse C δ (C v + δ • v) = v := by
  let D : E →ₗ[ℝ] E := C + δ • LinearMap.id
  have hd' (x : E) (hx : x ≠ 0) : 0 < ⟪D x,x⟫ := by
    change 0 < ⟪C x + δ • x,x⟫
    rw [inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq]
    exact add_pos_of_nonneg_of_pos (hp x) (mul_pos hd (pow_pos (norm_pos_iff.mpr hx) _))
  have h : ∃ L : E →ₗ[ℝ] E, ∀ x, L (C x + δ • x) = x := positive_form_inverse D hd'
  unfold shiftedInverse
  rw [dite_eq_left h]
  exact h.choose_spec v

end P21481
