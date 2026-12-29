import P21481.AngleDerivative
import P21481.RankDet
open Set Metric Filter Topology
open scoped RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {V : Submodule ℝ E} {e y : E} {W : Set V}

noncomputable def coneShear (e : E) (w : V) : E →ₗ[ℝ] E :=
  LinearMap.id + (innerSL ℝ e).toLinearMap.smulRight (-(w:E))

omit [FiniteDimensional ℝ E] in
theorem coneShear_apply (e x : E) (w : V) :
    coneShear e w x = x - ⟪e,x⟫ • (w:E) := by
  simp [coneShear,sub_eq_add_neg]

theorem coneShear_det (ho : e ∈ Vᗮ) (w : V) : (coneShear e w).det = 1 := by
  rw [coneShear,det_rank_update,map_neg,ContinuousLinearMap.coe_coe,innerSL_apply_apply,
    Submodule.inner_left_of_mem_orthogonal w.property ho,neg_zero,add_zero]

theorem coneShear_coords (ho : e ∈ Vᗮ) (hb : 0 < ⟪e,y⟫) (v : E) :
    let S := coneShear e (sectionAngle V e y)
    V.orthogonalProjectionOnto (S v) = ⟪e,y⟫ • angleDerivative V e y v ∧
    Vᗮ.orthogonalProjectionOnto (S v) = Vᗮ.orthogonalProjectionOnto v ∧
    ⟪e,S v⟫ = ⟪e,v⟫ := by
  intro S
  unfold S
  rw [coneShear_apply,map_sub,map_smul,V.orthogonalProjectionOnto_mem_subspace_eq_self,
    map_sub,map_smul,Vᗮ.orthogonalProjectionOnto_apply_of_mem_orthogonal
      (show (sectionAngle V e y:E) ∈ Vᗮᗮ by simp),smul_zero,sub_zero,
    inner_sub_right,real_inner_smul_right,
    Submodule.inner_left_of_mem_orthogonal (sectionAngle V e y).property ho,mul_zero,sub_zero]
  simp [angleDerivative,smul_inv_smul₀ hb.ne']
end P21481
