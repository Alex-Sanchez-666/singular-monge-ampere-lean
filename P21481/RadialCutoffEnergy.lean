import P21481.JointRadialLaw
import Mathlib.LinearAlgebra.Trace
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
theorem radial_cutoff_energy (C L J : E →ₗ[ℝ] E) {y p : E} {ρ b : ℝ}
    (hp : 0 < ρ) (hb : 1 < b) (hy : ⟪p,y⟫ = ρ)
    (hc : C y = (b * (b-1) * ρ^(b-1)) • p)
    (hl : ∀ v, L (C v) = v) (hj : J y = 0) :
    ⟪p,L p⟫ = ρ ^ (2-b) / (b * (b-1)) ∧ J (L p) = 0 := by
  have hb' : 0 < b - 1 := sub_pos.mpr hb
  have hb0 : 0 < b := zero_lt_one.trans hb
  have h : 0 < b * (b-1) * ρ^(b-1) := by positivity
  have he := hl y
  rw [hc,map_smul] at he
  have hi : L p = (b * (b-1) * ρ^(b-1))⁻¹ • y := by
    rw [← he,inv_smul_smul₀ h.ne']
  rw [hi,real_inner_smul_right,hy,map_smul,hj,smul_zero]
  refine ⟨?_,rfl⟩
  rw [Real.rpow_sub hp,Real.rpow_one,Real.rpow_sub hp,Real.rpow_two]
  field_simp

end P21481
