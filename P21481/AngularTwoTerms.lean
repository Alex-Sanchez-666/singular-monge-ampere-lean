import P21481.AngularNorm
open Set Metric Filter Topology
open scoped RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {V : Submodule ℝ E} {e x y : E} {W : Set V}
variable {l a : ℕ} {f : V → ℝ} {D : V → V}

noncomputable def angularSize (a : ℕ) (f : V → ℝ) (D : V → V) (w : V) :=
  Real.sqrt ((angularEuler a f D w)^2 + ‖D w‖^2)

theorem angularRank_two_terms (ha : 0 < l) (a : ℕ) (f : V → ℝ) (D : V → V)
    (he : ‖e‖ = 1) (ho : e ∈ Vᗮ) (hb : 0 < ⟪e,y⟫) :
    let w := sectionAngle V e y
    ‖angularRank e l a f D y‖^2 =
      rayMono e (2*l) (2*(a+1)) y * (angularSize a f D w)^2 +
      4*(l:ℝ)*((l:ℝ)-a)*(rayMono e (2*l-1) (2*a) y * (f w)^2) := by
  intro w
  have hy := ray_ne_zero hb
  rw [angularRank_sq l a f D he ho hb,angularSize,Real.sq_sqrt (by positivity)]
  unfold angularWeight rayMono w
  rw [div_pow,mul_pow,← pow_mul (‖y‖^2) l 2,mul_comm l 2,
    show (‖y‖^2)^(2*l) = (‖y‖^2)^(2*l-1)*‖y‖^2 by
      rw [← pow_succ, Nat.sub_add_cancel (by omega)]]
  simp only [inv_pow,pow_mul ⟪e,y⟫ 2,
    show 2*(a+1) = 2*a+2 by omega,pow_add]
  field_simp
  ring
end P21481
