import P21481.HessianSubOn
open Set Filter Topology
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem hessian_smul_on {D : Set E} (ho : IsOpen D) {U : E → ℝ}
    (hU : ∀ x ∈ D, ContDiffAt ℝ 2 U x) {x : E} (hx : x ∈ D) (a : ℝ) :
    fderiv ℝ (gradient (a • U)) x = a • fderiv ℝ (gradient U) x := by
  have he : gradient (a • U) =ᶠ[𝓝 x] a • gradient U := by
    filter_upwards [ho.mem_nhds hx] with y hy
    have hd := ((hU y hy).differentiableAt (by norm_num)).hasFDerivAt.const_smul a
    unfold gradient
    rw [hd.fderiv,map_smul]
    rfl
  rw [he.fderiv_eq]
  exact (((gradient_c_one (hU x hx)).differentiableAt one_ne_zero).hasFDerivAt.const_smul a).fderiv

end P21481
