import P21481.CylinderLimitSplit
import P21481.ProjectedMass
import P21481.ProjectedCylinder
import P21481.ProjectedLIntegral
import P21481.CompactTestBound
import P21481.AxisStretch
open MeasureTheory Set Metric Filter Topology
open scoped ENNReal Pointwise RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

theorem cylinder_coordinates (V : Submodule ℝ E) {r t : ℝ} (hr : 0 < r) (ht : 0 < t) :
    ∃ T L D : E ≃ₗ[ℝ] E, (∀ x y : E, ⟪L y,T x⟫ = t * ⟪y,x⟫) ∧
      volumeFactor L = r ^ Module.finrank ℝ V ∧
      (∀ x : E, D (T x) = (t/r) • x) ∧
      (∀ x : E, D x = V.starProjection x + r⁻¹ • Vᗮ.starProjection x) ∧
      (∀ (x : V) (z : Vᗮ), T ((x:E)+(z:E)) = (t/r) • (x:E) + t • (z:E)) := by
  have he (x : E) : axisStretch V r x = x + (r-1) • V.starProjection x := rfl
  have hi : Function.Injective (axisStretch V r) := by
    intro x y h
    rw [he,he] at h
    have hh := congrArg V.starProjection h
    rw [map_add,map_smul,V.starProjection_eq_self_iff.mpr (V.starProjection_apply_mem x),
      map_add,map_smul,V.starProjection_eq_self_iff.mpr (V.starProjection_apply_mem y)] at hh
    simp only [sub_smul,one_smul,add_sub_cancel] at hh
    have hp : V.starProjection x = V.starProjection y := by
      exact smul_right_injective E hr.ne' hh
    rw [hp] at h
    exact add_right_cancel h
  let L := LinearEquiv.ofBijective (axisStretch V r)
    ⟨hi,LinearMap.injective_iff_surjective.mp hi⟩
  obtain ⟨T,D,hpair,hdt,hd⟩ := paired_coordinates L ht hr
  have hform (x : E) : D x = V.starProjection x + r⁻¹ • Vᗮ.starProjection x := by
    have ha : LinearMap.adjoint L.toLinearMap x = axisStretch V r x := by
      apply ext_inner_right ℝ
      intro y
      rw [LinearMap.adjoint_inner_left]
      change ⟪x,axisStretch V r y⟫ = _
      rw [he,he,inner_add_right,inner_add_left,real_inner_smul_right,real_inner_smul_left,
        V.inner_starProjection_left_eq_right]
    rw [hd,ha,he,V.starProjection_orthogonal_val,smul_add,smul_smul,
      mul_sub,inv_mul_cancel₀ hr.ne',mul_one]
    module
  refine ⟨T,L,D,hpair,?_,hdt,hform,?_⟩
  · change |LinearMap.det (axisStretch V r)| = _
    rw [axisStretch_det,abs_of_pos (by positivity)]
  intro x z
  apply D.injective
  have hz : V.starProjection z = 0 :=
    congrArg V.subtype (V.orthogonalProjectionOnto_apply_of_mem_orthogonal z.property)
  rw [hdt,hform,V.starProjection_orthogonal_val,map_add,map_smul,map_smul,
    V.starProjection_eq_self_iff.mpr x.property,hz,smul_zero,add_zero,add_sub_cancel_left,
    smul_smul,smul_add,div_eq_inv_mul]

end P21481
