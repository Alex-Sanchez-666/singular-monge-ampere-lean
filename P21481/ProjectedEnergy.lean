import P21481.ConeShear
open Set Metric Filter Topology
open scoped RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {V : Submodule ℝ E} {e y : E} {W : Set V}

theorem projected_energy_bound {M : ℝ} (he : ‖e‖ = 1) (hb : 0 < ⟪e,y⟫)
    (hw : ‖sectionAngle V e y‖^2 ≤ M) (v : E) :
    ‖V.orthogonalProjectionOnto v‖^2/‖y‖^2 ≤
      2*‖angleDerivative V e y v‖^2 + 2*M*(⟪e,v⟫/⟪e,y⟫)^2 := by
  let w := sectionAngle V e y
  let u := angleDerivative V e y v
  have hp : V.orthogonalProjectionOnto v = ⟪e,y⟫ • u + ⟪e,v⟫ • w := by
    simp [w,u,angleDerivative,smul_inv_smul₀ hb.ne']
  have hi := real_inner_le_norm e y
  rw [he,one_mul] at hi
  have ha := pow_le_pow_left₀ hb.le hi 2
  have ht : ‖V.orthogonalProjectionOnto v‖^2 ≤
      2*⟪e,y⟫^2*‖u‖^2 + 2*⟪e,v⟫^2*M := by
    rw [hp]
    apply (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans
    rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs]
    have h := sq_nonneg (|⟪e,y⟫| * ‖u‖ - |⟪e,v⟫| * ‖w‖)
    rw [sub_sq,mul_pow,mul_pow,sq_abs,sq_abs] at h
    rw [add_sq,mul_pow,mul_pow,sq_abs,sq_abs]
    linarith [mul_le_mul_of_nonneg_left (show ‖w‖^2 ≤ M from hw) (sq_nonneg ⟪e,v⟫)]
  apply le_trans (div_le_div_of_nonneg_left (sq_nonneg _) (pow_pos hb 2) ha)
  apply (div_le_iff₀ (pow_pos hb 2)).mpr
  unfold u at ht
  convert ht using 1
  field_simp
end P21481
