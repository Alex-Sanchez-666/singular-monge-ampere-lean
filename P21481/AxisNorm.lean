import P21481.VolumeFactor
import Mathlib.Analysis.InnerProductSpace.Adjoint
open Set Metric
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {d : ℕ} {v w : OrthonormalBasis (Fin d) ℝ E} {l : Fin d → ℝ}
    {A : E →ₗ[ℝ] E}

theorem axis_component (h : ∀ i, A (v i) = l i • w i) (x : E) (i : Fin d) :
    ⟪w i,A x⟫ = l i * ⟪v i,x⟫ := by
  have he := congrArg (fun z => ⟪w i,A z⟫) (v.sum_repr' x)
  simpa only [map_sum,map_smul,h,inner_sum,real_inner_smul_right,
    orthonormal_iff_ite.mp w.orthonormal,mul_ite,mul_zero,mul_one,
    Finset.sum_ite_eq,Finset.mem_univ,ite_true,ite_mul,zero_mul,mul_comm] using he.symm

theorem axis_norm_sq (h : ∀ i, A (v i) = l i • w i) (x : E) :
    ‖A x‖ ^ 2 = ∑ i, (l i * ⟪v i,x⟫)^2 := by
  rw [← w.sum_sq_inner_right]
  simp_rw [axis_component h]

theorem axis_norm_le (h : ∀ i, A (v i) = l i • w i) {M : ℝ} (hM : 0 ≤ M)
    (hl : ∀ i, |l i| ≤ M) (x : E) : ‖A x‖ ≤ M * ‖x‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [axis_norm_sq h,mul_pow,← v.sum_sq_inner_right,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right (sq_le_sq.mpr ((hl i).trans (le_abs_self M))) (sq_nonneg _)
end P21481
