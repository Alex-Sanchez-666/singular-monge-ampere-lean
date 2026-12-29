import P21481.AngularPotential
open Set Metric Filter Topology
open scoped RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {V : Submodule ℝ E} {e x y : E} {W : Set V}
variable {l a : ℕ} {f : V → ℝ} {D : V → V}

omit [FiniteDimensional ℝ E] in
theorem angularTerm_sq (a : ℕ) (f : V → ℝ) (D : V → V) (w : V)
    (he : ‖e‖ = 1) (ho : e ∈ Vᗮ) :
    ‖angularTerm e a f D w‖^2 = (angularEuler a f D w)^2 + ‖D w‖^2 := by
  rw [angularTerm,norm_sub_sq_real,real_inner_smul_right,
    Submodule.inner_right_of_mem_orthogonal (D w).property ho,norm_smul,he,
    Real.norm_eq_abs,mul_one,sq_abs]
  change ‖D w‖^2 - _ + _ = _
  ring

theorem angularTerm_pair (a : ℕ) (f : V → ℝ) (D : V → V) (hb : 0 < ⟪e,y⟫) :
    let w := sectionAngle V e y
    ⟪angularTerm e a f D w,y⟫ = -⟪e,y⟫*(a:ℝ)*f w := by
  intro w
  have hi : ⟪D w,w⟫ = ⟪e,y⟫⁻¹ * ⟪(D w:E),y⟫ := by
    conv_lhs => rhs; unfold w sectionAngle
    rw [real_inner_smul_right,Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left]
  rw [angularTerm,inner_sub_left,real_inner_smul_left,angularEuler,hi]
  field_simp
  ring
end P21481
