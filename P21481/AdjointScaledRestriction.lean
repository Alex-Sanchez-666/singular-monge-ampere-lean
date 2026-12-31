import P21481.IntrinsicViewLaw
import P21481.LimitGradientLaw
import P21481.ProjectedWeightShape
import P21481.GapMassBound
import P21481.NormalizedFunctionalLimit
import P21481.VolumeFactor
open TopologicalSpace MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

open scoped InnerProductSpace

omit [MeasurableSpace E] [BorelSpace E] in
theorem adjoint_scaled_restriction (Q : E →L[ℝ] E)
    (hQ : LinearMap.adjoint Q.toLinearMap = Q.toLinearMap)
    (W : Submodule ℝ E) (T : W ≃ₗ[ℝ] W) (a : ℝ) (ht : ∀ z : W, (T z : E) = a • Q z) :
    LinearMap.adjoint T.toLinearMap = T.toLinearMap := by
  apply LinearMap.ext
  intro z
  apply ext_inner_left ℝ
  intro y
  rw [real_inner_comm,LinearMap.adjoint_inner_left]
  change ⟪(z:E),(T y:E)⟫ = ⟪(y:E),(T z:E)⟫
  rw [ht,ht,real_inner_smul_right,real_inner_smul_right]
  have he := LinearMap.adjoint_inner_left Q.toLinearMap (y:E) (z:E)
  rw [hQ] at he
  rw [real_inner_comm (Q z) (y:E)]
  exact congrArg (fun r : ℝ => a*r) he.symm

end P21481
