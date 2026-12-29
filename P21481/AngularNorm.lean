import P21481.AngularTerm
open Set Metric Filter Topology
open scoped RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {V : Submodule ℝ E} {e x y : E} {W : Set V}
variable {l a : ℕ} {f : V → ℝ} {D : V → V}

theorem angularRank_sq (l a : ℕ) (f : V → ℝ) (D : V → V)
    (he : ‖e‖ = 1) (ho : e ∈ Vᗮ) (hb : 0 < ⟪e,y⟫) :
    let w := sectionAngle V e y
    ‖angularRank e l a f D y‖^2 = (angularWeight e l a y)^2 *
      ((angularEuler a f D w)^2 + ‖D w‖^2 +
        4*(l:ℝ)*((l:ℝ)-a)*(⟪e,y⟫^2/‖y‖^2)*(f w)^2) := by
  intro w
  have hy := ray_ne_zero hb
  unfold angularRank
  dsimp only
  rw [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,norm_add_sq_real,norm_smul,
    mul_pow,Real.norm_eq_abs,sq_abs,real_inner_smul_left,
    real_inner_comm (angularTerm e a f D w) y,angularTerm_pair a f D hb,
    angularTerm_sq a f D w he ho]
  unfold w
  congr 1
  field_simp
  ring
end P21481
