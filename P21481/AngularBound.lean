import P21481.AngularLower
open Set Metric Filter Topology
open scoped RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {V : Submodule ℝ E} {e x y : E} {W : Set V}
variable {l a : ℕ} {f : V → ℝ} {D : V → V}

theorem angularSublevel_bound {d : ℕ} (hd : 2*l = d+(a+1))
    (he : ‖e‖ = 1) (ho : e ∈ Vᗮ) (hl : a ≤ l)
    (hp : ∀ w ∈ W, 1 ≤ angularEuler a f D w)
    (hy : y ∈ rankSublevel (sectionCone e W) (angularRank e l a f D)) :
    (‖y‖^2)^l < ⟪e,y⟫^(a+1) ∧
      ‖y‖^d * angularEuler a f D (sectionAngle V e y) < 1 ∧ ‖y‖ < 1 := by
  have hy0 := ray_ne_zero hy.1.1
  have hn := hp _ hy.1.2
  have hi := angularSublevel_power he ho hl hy
  refine ⟨lt_of_le_of_lt (le_mul_of_one_le_right (by positivity) hn) hi,?_⟩
  have hh := real_inner_le_norm e y
  rw [he,one_mul] at hh
  have h := hi.trans_le (pow_le_pow_left₀ hy.1.1.le hh _)
  rw [← pow_mul,hd,pow_add,mul_right_comm] at h
  have hr : ‖y‖^d * angularEuler a f D (sectionAngle V e y) < 1 := by
    apply (mul_lt_mul_iff_left₀ (by positivity : 0 < ‖y‖^(a+1))).mp
    rwa [one_mul]
  refine ⟨hr,?_⟩
  by_contra! hg
  exact hr.not_ge (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hg) hn)
end P21481
