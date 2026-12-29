import P21481.RankDet
open Set Metric Filter Topology
open scoped RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {V : Submodule ℝ E} {e y : E} {W : Set V}

noncomputable def axialBlock (e : E) (A b : ℝ) : E →ₗ[ℝ] E :=
  A⁻¹ • (LinearMap.id + (innerSL ℝ e).toLinearMap.smulRight ((A/b^2) • e))

omit [FiniteDimensional ℝ E] in
theorem axialBlock_pair (e x y : E) {A : ℝ} (ha : 0 < A) {b : ℝ} (hb : 0 < b) :
    ⟪axialBlock e A b x,y⟫ = ⟪x,y⟫/A + ⟪e,x⟫*⟪e,y⟫/b^2 := by
  simp only [axialBlock,LinearMap.smul_apply,LinearMap.add_apply,LinearMap.id_apply,
    LinearMap.smulRight_apply,real_inner_smul_left,inner_add_left,ContinuousLinearMap.coe_coe,
    innerSL_apply_apply]
  field_simp

theorem axialBlock_det {l : ℕ} (hd : Module.finrank ℝ E = l+1)
    (he : ‖e‖ = 1) {A b : ℝ} (ha : 0 < A) (hb : 0 < b) :
    (axialBlock e A b).det = (1+b^2/A)/(A^l*b^2) := by
  rw [axialBlock,LinearMap.det_smul,det_rank_update,hd,map_smul,smul_eq_mul,
    ContinuousLinearMap.coe_coe,innerSL_apply_apply,real_inner_self_eq_norm_sq,he,
    one_pow,mul_one,inv_pow,pow_succ]
  field_simp
  ring
end P21481
