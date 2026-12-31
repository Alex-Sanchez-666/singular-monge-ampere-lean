import P21481.RadialAnnulusQuadratic
open MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

omit [InnerProductSpace ℝ E] in
theorem quadratic_sublevel_sandwich {x : E} {r a h δ : ℝ} (hr : 0 < r)
    (ha : 0 < a) (hh : 0 < h) (hsmall : h ≤ a/8*r^2) (hd : δ ≤ h/8)
    {F Q : E → ℝ} (hq : ∀ y, a*dist y x ^ 2 ≤ Q y)
    (he : ∀ y ∈ ball x r, |F y - Q y| ≤ Q y / 8 + δ) :
    {y | Q y < 3/4*h} ⊆ {y ∈ ball x r | F y < h} ∧
    closure {y ∈ ball x r | F y < h} ⊆ closedBall x (r/2) ∧
    {y ∈ ball x r | F y < h} ⊆ {y | Q y < 3/2*h} ∧
    ∀ y ∈ {y ∈ ball x r | F y < h}, -(2*h) ≤ F y - h := by
  have hout (y) (hy : y ∈ ball x r) (hy' : F y < h) : Q y < 3/2*h := by
    linarith [(abs_le.mp (he y hy)).1]
  have hrad (y) (hy : Q y < 3/2*h) : dist y x < r/2 := by
    by_contra! h
    have hu := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (half_pos hr).le h 2) ha.le
    linarith [hq y]
  refine ⟨?_,closure_minimal ?_ isClosed_closedBall,fun y hy => hout y hy.1 hy.2,?_⟩
  · intro y hy
    change Q y < 3/4*h at hy
    have hb := mem_ball.mpr ((hrad y (by linarith)).trans (half_lt_self hr))
    exact ⟨hb,by linarith [(abs_le.mp (he y hb)).2]⟩
  · intro y hy
    exact mem_closedBall.mpr (hrad y (hout y hy.1 hy.2)).le
  · intro y hy
    have hp := (mul_nonneg ha.le (sq_nonneg _)).trans (hq y)
    linarith [(abs_le.mp (he y hy.1)).1]

end P21481
