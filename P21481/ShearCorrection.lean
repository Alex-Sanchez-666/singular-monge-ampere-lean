import P21481.ShortSpace
open Set Metric Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {d : ℕ}

/-- Use two opposite lifts per short coordinate. On the cone both
coefficients are nonnegative and their sum is 4b times the axial coordinate. -/
noncomputable def shearCorrection (v : OrthonormalBasis (Fin d) ℝ E) (a : Fin d)
    (e : E) (b : ℝ) (r s : Fin d → E) : E →ₗ[ℝ] E :=
  ∑ i ∈ Finset.Ici a,
    ((innerSL ℝ ((2*b) • e - (1/2:ℝ) • v i)).toLinearMap.smulRight (r i) +
    (innerSL ℝ ((2*b) • e + (1/2:ℝ) • v i)).toLinearMap.smulRight (s i))

theorem correction_apply (v : OrthonormalBasis (Fin d) ℝ E) (a : Fin d)
    (e : E) (b : ℝ) (r s : Fin d → E) (x : E) :
    shearCorrection v a e b r s x = ∑ i ∈ Finset.Ici a,
      (((4*b*⟪e,x⟫ - ⟪v i,x⟫)/2) • r i + ((4*b*⟪e,x⟫ + ⟪v i,x⟫)/2) • s i) := by
  unfold shearCorrection
  rw [LinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  simp only [LinearMap.add_apply,LinearMap.smulRight_apply,ContinuousLinearMap.coe_coe,
    show ∀ y : E, innerSL ℝ y x = ⟪y,x⟫ from fun _ => rfl,inner_sub_left,inner_add_left,
    real_inner_smul_left]
  congr 2 <;> ring

theorem correction_long (v : OrthonormalBasis (Fin d) ℝ E) (a : Fin d)
    {e : E} (he : e ∈ shortSpace v a.val) (b : ℝ) (r s : Fin d → E)
    (j : Fin d) (hj : j.val < a.val) : shearCorrection v a e b r s (v j) = 0 := by
  rw [correction_apply]
  apply Finset.sum_eq_zero
  intro i hi
  have hji : j < i := lt_of_lt_of_le (show j < a from hj) (Finset.mem_Ici.mp hi)
  rw [real_inner_comm (v j) e,he j hj,v.orthonormal.2 hji.ne']
  simp

theorem correction_short (v : OrthonormalBasis (Fin d) ℝ E) (a : Fin d)
    (e : E) (b : ℝ) {r s : Fin d → E}
    (hr : ∀ i ∈ Finset.Ici a, ∀ w ∈ shortSpace v a.val, ⟪w,r i⟫ = ⟪w,v i⟫)
    (hs : ∀ i ∈ Finset.Ici a, ∀ w ∈ shortSpace v a.val, ⟪w,s i⟫ = ⟪w,-v i⟫)
    (j : Fin d) (hj : a.val ≤ j.val) (x : E) :
    ⟪v j,shearCorrection v a e b r s x⟫ = -⟪v j,x⟫ := by
  rw [correction_apply,inner_sum,Finset.sum_eq_single_of_mem j
    (Finset.mem_Ici.mpr (show a ≤ j from hj))]
  · have hm : j ∈ Finset.Ici a := Finset.mem_Ici.mpr (show a ≤ j from hj)
    have h := short_axis_mem v hj
    rw [inner_add_right,real_inner_smul_right,real_inner_smul_right,hr j hm _ h,hs j hm _ h,
      inner_neg_right,show ⟪v j,v j⟫ = 1 by simp]
    ring
  intro i hi hij
  have h := short_axis_mem v hj
  rw [inner_add_right,real_inner_smul_right,real_inner_smul_right,hr i hi _ h,hs i hi _ h,
    inner_neg_right,v.orthonormal.2 hij.symm]
  ring
end P21481
