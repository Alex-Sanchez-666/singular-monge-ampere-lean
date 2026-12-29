import P21481.AngularModel
open Set Metric Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {A B : E →ₗ[ℝ] E}

theorem angularModel_positive {q : E → ℝ} {z : E} (h : q z < 1) (β : ℝ) :
    (angularModel q z β).IsSymmetric ∧
      ∀ v, v ≠ 0 → 0 < ⟪angularModel q z β v,v⟫ := by
  constructor
  · intro v w
    rw [real_inner_comm _ v]
    simp only [angularModel,LinearMap.smul_apply,LinearMap.add_apply,
      LinearMap.id_apply,LinearMap.smulRight_apply,real_inner_smul_left,inner_add_left,
      inner_gradient_left,ContinuousLinearMap.coe_coe]
    rw [real_inner_comm v w]
    ring
  intro v hv
  rw [angularModel_form]
  have hd := sub_pos.mpr h
  positivity
end P21481
