import P21481.AngularTraceAE
import Mathlib.Analysis.InnerProductSpace.Trace
open TopologicalSpace Metric Set Filter Topology MeasureTheory
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [FiniteDimensional ℝ E]

theorem soft_position_trace (J L Q : E →ₗ[ℝ] E) (p Z : E) (a t : ℝ)
    (hl : L.IsSymmetric) (hj : J (L p) = 0)
    (hq : ∀ v, Q v = a • J v + (t * ⟪p,v⟫) • Z) :
    LinearMap.trace ℝ E (Q.comp (L.comp (LinearMap.adjoint Q))) =
      a^2 * LinearMap.trace ℝ E (J.comp (L.comp (LinearMap.adjoint J))) +
      t^2 * ⟪p,L p⟫ * ‖Z‖^2 := by
  have had (z : E) : LinearMap.adjoint Q z =
      a • LinearMap.adjoint J z + (t * ⟪Z,z⟫) • p := by
    apply ext_inner_left ℝ
    intro v
    rw [LinearMap.adjoint_inner_right,hq,inner_add_left,inner_add_right,
      real_inner_smul_left,real_inner_smul_left,real_inner_smul_right,
      real_inner_smul_right,LinearMap.adjoint_inner_right,real_inner_comm p v]
    ring
  let e := stdOrthonormalBasis ℝ E
  have he (z : E) :
      ⟪z,Q (L (LinearMap.adjoint Q z))⟫ =
        a^2 * ⟪z,J (L (LinearMap.adjoint J z))⟫ +
        (t^2 * ⟪p,L p⟫) * (⟪Z,z⟫ * ⟪z,Z⟫) := by
    have hz : ⟪p,L (LinearMap.adjoint J z)⟫ = 0 := by
      rw [← hl p,LinearMap.adjoint_inner_right,hj,inner_zero_left]
    rw [had,map_add,map_smul,map_smul,hq,map_add,map_smul,map_smul,hj,smul_zero,
      add_zero]
    simp only [inner_add_right,real_inner_smul_right,hz]
    ring
  rw [LinearMap.trace_eq_sum_inner _ e,LinearMap.trace_eq_sum_inner _ e]
  simp only [LinearMap.comp_apply,he,Finset.sum_add_distrib,← Finset.mul_sum,
    e.sum_inner_mul_inner,real_inner_self_eq_norm_sq]

end P21481
