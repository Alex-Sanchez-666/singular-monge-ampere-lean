import P21481.PlaneAxisDilate
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

theorem plane_line_projection {V : Submodule ℝ E} (hv : Module.finrank ℝ V = 1)
    (e : V) (he : ‖e‖ = 1) (x : E) :
    ‖V.orthogonalProjectionOnto x‖^(2:ℝ) = ⟪x,(e:E)⟫^2 := by
  have hn : e ≠ 0 := norm_ne_zero_iff.mp (by rw [he]; norm_num)
  obtain ⟨c,hc⟩ := (finrank_eq_one_iff_of_nonzero' e hn).mp hv (V.orthogonalProjectionOnto x)
  rw [← Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right,← hc,real_inner_smul_left,
    real_inner_self_eq_norm_sq,norm_smul,he,Real.norm_eq_abs,Real.rpow_two,mul_one,sq_abs]
  ring
end P21481
