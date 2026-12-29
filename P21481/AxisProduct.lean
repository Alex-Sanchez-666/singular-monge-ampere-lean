import P21481.VolumeFactor
import Mathlib.Analysis.InnerProductSpace.SingularValues
open Set Metric
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem axis_product (L : E ≃ₗ[ℝ] E) {d : ℕ} (hd : Module.finrank ℝ E = d) :
    volumeFactor L = ∏ i : Fin d, L.toLinearMap.singularValues i := by
  let A := L.toLinearMap
  let b := stdOrthonormalBasis ℝ E
  have ha : LinearMap.det A.adjoint = LinearMap.det A := by
    rw [← LinearMap.det_toMatrix b.toBasis,LinearMap.toMatrix_adjoint b b,
      Matrix.det_conjTranspose,LinearMap.det_toMatrix]
    simp
  have ht := A.isSymmetric_adjoint_comp_self.det_eq_prod_eigenvalues hd
  rw [LinearMap.det_comp,ha] at ht
  have he : volumeFactor L ^ 2 = (∏ i : Fin d, A.singularValues i) ^ 2 := by
    unfold volumeFactor
    rw [sq_abs,pow_two,← Finset.prod_pow]
    simp_rw [A.sq_singularValues_fin hd]
    simpa only [RCLike.ofReal_real_eq_id,id_eq] using ht
  exact (sq_eq_sq₀ (volumeFactor_pos L).le
    (Finset.prod_nonneg fun (i : Fin d) _ => A.singularValues_nonneg i)).mp he
end P21481
