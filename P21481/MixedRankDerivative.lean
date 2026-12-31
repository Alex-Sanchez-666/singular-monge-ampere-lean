import P21481.DeterminantRankOneDerivative
open MeasureTheory Set Metric Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem mixed_rank_derivative (A : E →L[ℝ] E) (w y : E) :
    fderiv ℝ (fun H : E →L[ℝ] E => H.det) A ((innerSL ℝ w).smulRight (A y)) =
      A.det * ⟪w,y⟫ := by
  let R := (innerSL ℝ w).smulRight (A y)
  let F := fun H : E →L[ℝ] E => H.det
  have h : DifferentiableAt ℝ F A := determinant_smooth.differentiable (by simp) A
  have hp : HasDerivAt (fun s : ℝ => A + s • R) R 0 := by
    simpa only [one_smul] using (((hasDerivAt_id' (0:ℝ)).smul_const R).const_add A)
  have hd := h.hasFDerivAt.comp_hasDerivAt_of_eq 0 hp (by simp)
  have he : (fun s : ℝ => F (A + s • R)) = fun s => A.det * (1 + s * ⟪w,y⟫) := by
    funext s
    let f := s • (innerSL ℝ w).toLinearMap
    have hh : (A + s • R).toLinearMap = A.toLinearMap.comp (LinearMap.id + f.smulRight y) := by
      ext v
      simp [R,f,smul_smul]
    change LinearMap.det (A + s • R).toLinearMap = _
    rw [hh,LinearMap.det_comp,det_rank_update]
    rfl
  have h' : HasDerivAt (fun s : ℝ => F (A + s • R)) (A.det * ⟪w,y⟫) 0 := by
    rw [he]
    simpa only [one_mul] using ((((hasDerivAt_id' (0:ℝ)).mul_const ⟪w,y⟫).const_add 1).const_mul A.det)
  exact hd.unique h'

theorem determinant_derivative_sum (A H : E →L[ℝ] E) (B : E → E)
    (hb : ∀ v, A (B v) = v) :
    let b := stdOrthonormalBasis ℝ E
    fderiv ℝ (fun T : E →L[ℝ] E => T.det) A H =
      A.det * ∑ i, ⟪b i,B (H (b i))⟫ := by
  intro b
  have he : H = ∑ i, (innerSL ℝ (b i)).smulRight (A (B (H (b i)))) := by
    ext v
    rw [sum_apply]
    have hh := congrArg H (b.sum_repr v)
    simp only [map_sum,map_smul,OrthonormalBasis.repr_apply_apply] at hh
    simp only [hb]
    exact hh.symm
  conv_lhs => rw [he,map_sum]
  simp_rw [mixed_rank_derivative,Finset.mul_sum]

end P21481
