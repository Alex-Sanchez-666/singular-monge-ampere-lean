import P21481.ModelHessianDet
import Mathlib.Tactic.Module
open MeasureTheory Set Metric Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem model_hessian_inverse {d : ℕ} (hd : 0 < d) {ω r : ℝ} (hω : 0 < ω)
    (hr : 0 < r) {θ : E} (hθ : ‖θ‖ = 1) :
    let x := r • θ
    let K := (1/ω)^((d:ℝ)⁻¹) * ‖x‖ ^ ((d:ℝ)⁻¹ - 1)
    ∀ v : E, fderiv ℝ (gradient (modelRadial d ω)) x
      (K⁻¹ • (v + ((d:ℝ)-1) • (⟪θ,v⟫ • θ))) = v := by
  intro x K v
  have hx : x ≠ 0 := smul_ne_zero hr.ne' (norm_pos_iff.mp (by rw [hθ]; norm_num))
  have hk : 0 < K := by unfold K; positivity
  have h : gradient (modelRadial d ω) =ᶠ[𝓝 x] fun y =>
      ((1/ω)^((d:ℝ)⁻¹) * ‖y‖^((d:ℝ)⁻¹-1)) • y := by
    filter_upwards [isOpen_ne.mem_nhds hx] with y hy
    exact (model_gradient hd ω hy).gradient
  have he : Submodule.span ℝ {x} = Submodule.span ℝ {θ} :=
    Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.mpr hr.ne') θ
  rw [h.fderiv_eq,(radial_field_derivative _ _ hx).fderiv,he]
  let P := axisStretch (Submodule.span ℝ {θ}) ((d:ℝ)⁻¹)
  change K • P (K⁻¹ • _) = v
  rw [map_smul,smul_inv_smul₀ hk.ne']
  have ht : P θ = (d:ℝ)⁻¹ • θ := by
    simp [P,axisStretch,Submodule.starProjection_singleton,hθ,sub_smul]
  have hv : P v = v + ((d:ℝ)⁻¹-1) • (⟪θ,v⟫ • θ) := by
    simp [P,axisStretch,Submodule.starProjection_singleton,hθ]
  rw [map_add,map_smul,map_smul,ht,hv,smul_comm ⟪θ,v⟫,smul_smul ((d:ℝ)-1),add_assoc,← add_smul,
    show (d:ℝ)⁻¹-1+((d:ℝ)-1)*(d:ℝ)⁻¹ = 0 by field_simp; ring,zero_smul,add_zero]

end P21481
