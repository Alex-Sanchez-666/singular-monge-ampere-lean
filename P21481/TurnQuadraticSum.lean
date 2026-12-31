import P21481.AngularTraceAE
import Mathlib.Analysis.InnerProductSpace.Trace
open TopologicalSpace Metric Set Filter Topology MeasureTheory
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {k : ℕ} (b : OrthonormalBasis (Fin k) ℝ E)

theorem turn_quadratic_sum (A : E →ₗ[ℝ] E) (x : E) (hx : ‖x‖ = 1) (ha : A x = 0) :
    (∑ i, ∑ j, ⟪A (⟪b i,x⟫ • b j - ⟪b j,x⟫ • b i),⟪b i,x⟫ • b j - ⟪b j,x⟫ • b i⟫) =
      2 * LinearMap.trace ℝ E A := by
  have hs : ∑ i, ⟪b i,x⟫ ^ 2 = 1 := by
    have h := b.sum_inner_mul_inner x x
    simp_rw [real_inner_comm (b _) x] at h
    simpa [sq,real_inner_self_eq_norm_sq,hx] using h
  have hc (i : Fin k) : ∑ j, ⟪b i,x⟫ * (⟪b j,x⟫ * ⟪A (b j),b i⟫) = 0 := by
    have h := congrArg (fun z => ⟪A z,b i⟫) (b.sum_repr x)
    simp only [map_sum,map_smul,sum_inner,real_inner_smul_left,ha,inner_zero_left,
      OrthonormalBasis.repr_apply_apply] at h
    rw [← Finset.mul_sum,h,mul_zero]
  let f := fun i j => ⟪b i,x⟫^2 * ⟪A (b j),b j⟫
  let g := fun i j => ⟪b i,x⟫ * (⟪b j,x⟫ * ⟪A (b j),b i⟫)
  have he (i j : Fin k) :
      ⟪A (⟪b i,x⟫ • b j - ⟪b j,x⟫ • b i),⟪b i,x⟫ • b j - ⟪b j,x⟫ • b i⟫ =
        f i j + f j i - g i j - g j i := by
    simp only [map_sub,map_smul,inner_sub_left,inner_sub_right,real_inner_smul_left,
      real_inner_smul_right,f,g]
    ring
  have hf : ∑ i, ∑ j, f i j = LinearMap.trace ℝ E A := by
    unfold f
    simp_rw [← Finset.mul_sum]
    rw [← Finset.sum_mul,hs,one_mul,LinearMap.trace_eq_sum_inner A b]
    exact Finset.sum_congr rfl fun i _ => real_inner_comm _ _
  have hg : ∑ i, ∑ j, g i j = 0 := Finset.sum_eq_zero fun i _ => hc i
  simp_rw [he,Finset.sum_sub_distrib,Finset.sum_add_distrib]
  rw [hf,hg,Finset.sum_comm (f := fun i j => f j i),hf,
    Finset.sum_comm (f := fun i j => g j i),hg]
  ring

end P21481
