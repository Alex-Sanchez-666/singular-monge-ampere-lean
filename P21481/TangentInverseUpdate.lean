import P21481.JointRadialLaw
import Mathlib.LinearAlgebra.Trace
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
theorem tangent_inverse_update (A B C L : E →ₗ[ℝ] E) (x : E) {s m : ℝ}
    (hs : 0 < s) (hab : ∀ v, A (B v) = v) (hl : ∀ v, L (C v) = v)
    (hc : ∀ v, C v = s • (A v + (m * ⟪x,v⟫) • x))
    (z : E) (hz : ⟪x,B z⟫ = 0) :
    L z = s⁻¹ • B z := by
  have h : C (B z) = s • z := by simp [hc,hab,hz]
  have he := hl (B z)
  rw [h,map_smul] at he
  rw [← he,inv_smul_smul₀ hs.ne']

end P21481
