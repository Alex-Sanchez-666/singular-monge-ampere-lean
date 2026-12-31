import P21481.Restriction
open MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

omit [InnerProductSpace ℝ E] in
theorem quadratic_section_geometry {x₀ : E} {r a b c δ : ℝ} (hr : 0 < r)
    (ha : 0 < a) (hb : 0 < b) (_hc : 0 < c) (hc' : c ≤ 1) (hsmall : b*c^2 ≤ a/32)
    (hd : δ ≤ a/16*r^2) {f : E → ℝ}
    (hf : ∀ x ∈ ball x₀ r, a * dist x x₀ ^ 2 - δ ≤ f x ∧ f x ≤ b * dist x x₀ ^ 2 + δ) :
    let S := {x ∈ ball x₀ r | f x < a/8*r^2}
    ball x₀ (c*r) ⊆ S ∧ closure S ⊆ closedBall x₀ (r/2) ∧
      ∀ x ∈ S, -(a/4*r^2) ≤ f x - a/8*r^2 := by
  intro S
  have hp : 0 < a*r^2 := by positivity
  refine ⟨?_,closure_minimal ?_ isClosed_closedBall,?_⟩
  · intro x hx
    have h := ball_subset_ball (mul_le_of_le_one_left hr.le hc') hx
    refine ⟨h,lt_of_le_of_lt (hf x h).2 ?_⟩
    have hh := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ dist_nonneg (mem_ball.mp hx).le 2) hb.le
    linarith [mul_le_mul_of_nonneg_right hsmall (sq_nonneg r)]
  · intro x hx
    rw [mem_closedBall]
    by_contra! h
    have hh := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (half_pos hr).le h.le 2) ha.le
    linarith [(hf x hx.1).1,show f x < a/8*r^2 from hx.2]
  · intro x hx
    linarith [(hf x hx.1).1,mul_nonneg ha.le (sq_nonneg (dist x x₀))]

theorem inner_radius_exists {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∃ c > (0:ℝ), c ≤ 1 ∧ b*c^2 ≤ a/32 := by
  let c := min 1 (a/32/b)
  have h : c ≤ 1 := min_le_left _ _
  have hp : 0 < c := lt_min one_pos (by positivity)
  have hh : c ≤ a/32/b := min_le_right _ _
  refine ⟨c,hp,h,?_⟩
  rw [mul_comm,← le_div_iff₀ hb]
  nlinarith

end P21481
