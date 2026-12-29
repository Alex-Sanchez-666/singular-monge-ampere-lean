import P21481.VolumeFactor
import Mathlib.LinearAlgebra.Matrix.SchurComplement
open Set Metric
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem det_rank_update (x : E) (f : E →ₗ[ℝ] ℝ) :
    LinearMap.det (LinearMap.id + f.smulRight x) = 1 + f x := by
  classical
  let b := Module.finBasis ℝ E
  let u := fun i => b.repr x i
  let v := fun i => f (b i)
  have he : LinearMap.toMatrix b b (LinearMap.id + f.smulRight x) =
      1 + Matrix.replicateCol Unit u * Matrix.replicateRow Unit v := by
    rw [map_add,LinearMap.toMatrix_id]
    congr 1
    ext i j
    simp [LinearMap.toMatrix_apply,Matrix.mul_apply,u,v,mul_comm]
  rw [← LinearMap.det_toMatrix b,he,Matrix.det_one_add_replicateCol_mul_replicateRow]
  have hh := congrArg f (b.sum_repr x)
  simp only [map_sum,map_smul,smul_eq_mul] at hh
  simpa [dotProduct,u,v,map_sum,mul_comm] using congrArg (fun a : ℝ => 1+a) hh
end P21481
