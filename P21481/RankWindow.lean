import P21481.TubeSlopes

open Set Metric MeasureTheory Filter Topology
open scoped RealInnerProductSpace ENNReal
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {d : ℕ} [NeZero d]
  {u : E → ℝ} (q : SectionBlowup u d)

theorem rank_window {r R : ℝ} (hr : 0 < r) (hR : 0 < R) :
    ∀ᶠ n in atTop, ∀ T : E ≃ₗ[ℝ] E,
      (∀ x y : E, ⟪q.L n y,T x⟫ = q.t n * ⟪y,x⟫) →
      T '' ball (0:E) r ⊆ ball (0:E) R := by
  filter_upwards [q.width (r/R) (div_pos hr hR)] with n hw
  intro T hp
  rintro _ ⟨x,hx,rfl⟩
  let p := q.p n
  have ht := (q.heights n).1
  have h : ∀ i, |q.t n / p.l i| ≤ R/r := by
    intro i
    rw [abs_of_pos (div_pos ht (p.pos i)),div_le_div_iff₀ (p.pos i) hr]
    have hh := hw i
    rw [div_mul_eq_mul_div,div_le_iff₀ hR] at hh
    rw [mul_comm,mul_comm R]
    exact hh
  have he := axis_norm_le (A:=T.toLinearMap) (v:=p.v) (w:=p.w)
    (l:=fun i => q.t n / p.l i) (axis_rank p hp) (div_pos hR hr).le h x
  rw [mem_ball,dist_zero_right] at hx ⊢
  apply he.trans_lt
  exact (mul_lt_mul_of_pos_left hx (div_pos hR hr)).trans_eq (div_mul_cancel₀ R hr.ne')
end P21481
