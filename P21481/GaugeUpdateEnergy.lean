import P21481.RadialUpdatePositive
import P21481.RadialCutoffEnergy
import P21481.JointRadialLaw
import Mathlib.LinearAlgebra.Trace
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
theorem gauge_update_energy (A C L J : E →ₗ[ℝ] E) {x y p : E} {ρ b q : ℝ}
    (hp : 0 < ρ) (hb : 1 < b) (hq : 0 < q)
    (ha : ∀ v ≠ 0, 0 < ⟪A v,v⟫) (hs : A.IsSymmetric)
    (hy : A y = (q-1) • x) (hx : x = (q * ρ^(q-1)) • p) (he : ⟪p,y⟫ = ρ)
    (hc : ∀ v, C v = (b / q * ρ ^ (b-q)) •
      (A v + ((b/q-1) / ρ^q * ⟪x,v⟫) • x))
    (hl : ∀ v, L (C v) = v) (hj : J y = 0) :
    (∀ v ≠ 0, 0 < ⟪C v,v⟫) ∧
    ⟪p,L p⟫ = ρ ^ (2-b) / (b * (b-1)) ∧ J (L p) = 0 := by
  have hb0 : 0 < b := zero_lt_one.trans hb
  have hxy : ⟪x,y⟫ = q * ρ^q := by
    rw [hx,real_inner_smul_left,he,Real.rpow_sub hp,Real.rpow_one]
    field_simp
  have hm : q - 1 + (b/q-1) / ρ^q * ⟪x,y⟫ = b - 1 := by
    rw [hxy]
    field_simp
    ring
  refine ⟨radial_update_positive A C ha hs hy (by rw [hxy]; positivity)
    (by positivity) (hm.symm ▸ sub_pos.mpr hb) hc, radial_cutoff_energy C L J hp hb he ?_ hl hj⟩
  rw [hc,hy,← add_smul,hm,hx,smul_smul,smul_smul]
  congr 1
  rw [Real.rpow_sub hp,Real.rpow_sub hp,Real.rpow_one,Real.rpow_sub hp,Real.rpow_one]
  field_simp

end P21481
