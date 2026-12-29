import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Determinant
import Mathlib.Analysis.InnerProductSpace.Basic
open Set Metric
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {e y : E}

variable [FiniteDimensional ℝ E]

theorem det_two_updates (r s : E →ₗ[ℝ] ℝ) (y e : E) :
    LinearMap.det (LinearMap.id + r.smulRight y + s.smulRight e) =
      (1 + r y) * (1 + s e) - r e * s y := by
  classical
  let U : (Fin 2 → ℝ) →ₗ[ℝ] E :=
    (LinearMap.proj 0).smulRight y + (LinearMap.proj 1).smulRight e
  let V : E →ₗ[ℝ] (Fin 2 → ℝ) := LinearMap.pi ![r,s]
  let b := Module.finBasis ℝ E
  let c := Pi.basisFun ℝ (Fin 2)
  have heq : LinearMap.id + r.smulRight y + s.smulRight e =
      LinearMap.id + U.comp V := by
    ext z
    simp [U,V,add_assoc]
  rw [heq,← LinearMap.det_toMatrix b,map_add,LinearMap.toMatrix_id,
    LinearMap.toMatrix_comp b c b,Matrix.det_one_add_mul_comm,
    ← LinearMap.toMatrix_comp c b c,Matrix.det_fin_two]
  simp [U,V,c]
end P21481
