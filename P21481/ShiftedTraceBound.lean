import P21481.ShiftedCoercivity
import P21481.WeightedVarianceBound
import P21481.ClipCenter
import P21481.PositionFatou
open TopologicalSpace Metric Set Filter Topology MeasureTheory
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [FiniteDimensional ℝ E]

theorem shifted_trace_bound {C T J : E →ₗ[ℝ] E} {δ K : ℝ} (hd : 0 < δ)
    (hp : ∀ v, 0 ≤ ⟪C v,v⟫) (ht : ∀ v, T (C v + δ • v) = v)
    (hj : ∀ x, ‖x‖ = 1 → ‖LinearMap.adjoint J x‖ ≤ K) :
    LinearMap.trace ℝ E (J.comp (T.comp (LinearMap.adjoint J))) ≤
      (Module.finrank ℝ E : ℝ) * (K^2 / δ) := by
  have hb (x : E) (hx : ‖x‖ = 1) : ⟪x,J (T (LinearMap.adjoint J x))⟫ ≤ K^2 / δ := by
    rw [← LinearMap.adjoint_inner_left J]
    let v := LinearMap.adjoint J x
    have hv := shifted_coercivity hd hp (T v)
    rw [shifted_right_inverse ht v] at hv
    refine (real_inner_le_norm v (T v)).trans ?_
    refine (mul_le_mul_of_nonneg_left hv (norm_nonneg v)).trans ?_
    rw [← mul_div_assoc,← sq]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg v) (hj x hx) 2) hd.le
  let e := stdOrthonormalBasis ℝ E
  rw [LinearMap.trace_eq_sum_inner _ e]
  refine le_trans (Finset.sum_le_sum (s := Finset.univ) (fun i _ => hb (e i) (e.norm_eq_one i))) ?_
  simp

end P21481
