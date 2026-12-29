import P21481.SectionCone
open Set Metric Filter Topology
open scoped RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {V : Submodule ℝ E} {e x y : E} {W : Set V}

theorem sectionPolar_nonpos (hx : x ∈ sectionPolar e W) (hy : y ∈ sectionCone e W) :
    ⟪x,y⟫ ≤ 0 := by
  obtain ⟨t,ξ,rfl,h⟩ := hx
  have hl := h _ hy.2
  rw [sectionAngle,real_inner_smul_right,
    Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left] at hl
  rw [inner_add_left,real_inner_smul_left]
  have hp := mul_le_mul_of_nonneg_left hl hy.1.le
  rw [mul_add,← mul_assoc,mul_inv_cancel₀ hy.1.ne',one_mul,mul_zero] at hp
  linarith

theorem sectionPolar_of_nonpos (he : ‖e‖ = 1) (ho : e ∈ Vᗮ) (h0 : 0 ∈ W)
    (hx : ∀ y ∈ sectionCone e W, ⟪x,y⟫ ≤ 0) : x ∈ sectionPolar e W := by
  let ξ := V.orthogonalProjectionOnto x
  let t := ⟪x,e⟫
  let z := x - (t • e + (ξ:E))
  have hz : ⟪e,z⟫ = 0 := by
    unfold z t
    rw [inner_sub_right,inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq,
      he,Submodule.inner_left_of_mem_orthogonal ξ.property ho,real_inner_comm x e]
    ring
  have hv : V.orthogonalProjectionOnto z = 0 := by
    unfold z
    rw [map_sub,map_add,map_smul,V.orthogonalProjectionOnto_apply_of_mem_orthogonal ho,
      V.orthogonalProjectionOnto_mem_subspace_eq_self,smul_zero,zero_add]
    exact sub_self _
  have hz0 : z = 0 := by
    by_contra hn
    have hp : 0 < ⟪x,z⟫ := by
      have hh : 0 < ⟪z,z⟫ := by rw [real_inner_self_eq_norm_sq]; positivity
      have hξ : ⟪(ξ:E),z⟫ = 0 := by
        rw [← Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left,hv,inner_zero_right]
      rw [show x = z + (t • e + (ξ:E)) by unfold z; abel,
        inner_add_left,inner_add_left,real_inner_smul_left,hz,hξ]
      linarith
    let r := (1-t)/⟪x,z⟫
    have hb : ⟪e,e+r • z⟫ = 1 := by
      rw [inner_add_right,real_inner_smul_right,hz,real_inner_self_eq_norm_sq,he]
      ring
    have hmem : e+r • z ∈ sectionCone e W := by
      refine ⟨by rw [hb]; exact one_pos,?_⟩
      rw [sectionAngle,map_add,map_smul,V.orthogonalProjectionOnto_apply_of_mem_orthogonal ho,
        hv,smul_zero,zero_add,smul_zero]
      exact h0
    have h := hx _ hmem
    rw [inner_add_right,real_inner_smul_right,show r * ⟪x,z⟫ = 1-t from
      div_mul_cancel₀ _ hp.ne'] at h
    unfold t at h
    linarith
  refine ⟨t,ξ,sub_eq_zero.mp hz0,fun w hw => ?_⟩
  have hl := hx _ (sectionCone_vector he ho hw)
  rw [inner_add_right] at hl
  unfold ξ t
  rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right]
  exact hl
end P21481
