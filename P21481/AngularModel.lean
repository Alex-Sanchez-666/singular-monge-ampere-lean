import P21481.LineJet
import P21481.RankDet
import P21481.GaugeGradient
open Set Metric Filter Topology
open scoped ContDiff RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {W : Set E}

noncomputable def angularModel (q : E → ℝ) (z : E) (β : ℝ) : E →ₗ[ℝ] E :=
  (1-q z)^(-β) • (LinearMap.id +
    (fderiv ℝ q z).toLinearMap.smulRight ((1-q z)⁻¹ • gradient q z))

theorem angularModel_form (q : E → ℝ) (z v : E) (β : ℝ) :
    ⟪angularModel q z β v,v⟫ =
      (1-q z)^(-β)*(‖v‖^2 + (1-q z)⁻¹*(lineFirst q z v)^2) := by
  rw [angularModel,LinearMap.smul_apply,LinearMap.add_apply,LinearMap.id_apply,
    LinearMap.smulRight_apply,real_inner_smul_left,inner_add_left,
    real_inner_self_eq_norm_sq,real_inner_smul_left,real_inner_smul_left,inner_gradient_left]
  simp only [ContinuousLinearMap.coe_coe,lineFirst]
  ring

theorem angularModel_det {q : E → ℝ} {z : E} (h : q z < 1) (β : ℝ) :
    LinearMap.det (angularModel q z β) =
      (1-q z + ‖gradient q z‖^2) / ((1-q z)*((1-q z)^β)^(Module.finrank ℝ E)) := by
  have hd := sub_pos.mpr h
  have hp := Real.rpow_pos_of_pos hd β
  rw [angularModel,LinearMap.det_smul,det_rank_update,map_smul,smul_eq_mul,
    ContinuousLinearMap.coe_coe,← inner_gradient_left,real_inner_self_eq_norm_sq,
    Real.rpow_neg hd.le,inv_pow]
  field_simp
end P21481
