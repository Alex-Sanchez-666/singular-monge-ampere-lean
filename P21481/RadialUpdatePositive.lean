import P21481.JointRadialLaw
import Mathlib.LinearAlgebra.Trace
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
theorem radial_update_positive (A C : E →ₗ[ℝ] E) {x y : E} {s m d : ℝ}
    (ha : ∀ v ≠ 0, 0 < ⟪A v,v⟫) (hs : A.IsSymmetric)
    (hy : A y = d • x) (hp : 0 < ⟪x,y⟫)
    (ht : 0 < s) (hm : 0 < d + m * ⟪x,y⟫)
    (hc : ∀ v, C v = s • (A v + (m * ⟪x,v⟫) • x)) :
    ∀ v ≠ 0, 0 < ⟪C v,v⟫ := by
  intro v hv
  rw [hc,real_inner_smul_left,inner_add_left,real_inner_smul_left]
  apply mul_pos ht
  by_cases hz : ⟪x,v⟫ = 0
  · simpa [hz] using ha v hv
  let t := ⟪x,v⟫ / ⟪x,y⟫
  have h : 0 ≤ ⟪A (v - t • y),v - t • y⟫ := by
    by_cases he : v - t • y = 0
    · simp [he]
    exact (ha _ he).le
  have he : ⟪A v,y⟫ = d * ⟪x,v⟫ := by
    rw [hs,hy,real_inner_smul_right,real_inner_comm x v]
  rw [map_sub,map_smul,hy,inner_sub_left,inner_sub_right,real_inner_smul_right,he,real_inner_smul_left,
    real_inner_smul_left,inner_sub_right] at h
  have ht' : t * ⟪x,y⟫ = ⟪x,v⟫ := div_mul_cancel₀ _ hp.ne'
  rw [real_inner_smul_right,ht',sub_self] at h
  have hb : 0 ≤ ⟪A v,v⟫ * ⟪x,y⟫ - d * ⟪x,v⟫ ^ 2 := by
    have h' := mul_nonneg h hp.le
    nlinarith only [h',congrArg (fun u => d * ⟪x,v⟫ * u) ht']
  apply pos_of_mul_pos_left _ hp.le
  nlinarith only [hb,mul_pos hm (sq_pos_of_ne_zero hz)]

end P21481
