import P21481.SectionNormalization
import P21481.SectionChartHolder
import P21481.SectionUniformVolume
open MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {D A : Set E} {u f : E → ℝ} {x z p : E} {h r s R a b : ℝ}


theorem section_chart_at_minimum (L : E ≃ₗ[ℝ] E) (c : E) (hx : x ∈ D)
    (hi : ball (cutChart L c x) s ⊆ cutChart L c '' D)
    (ho : cutChart L c '' D ⊆ closedBall (0:E) R) :
    let T := cutChart L (-L x)
    T x = 0 ∧ ball (0:E) s ⊆ T '' D ∧ T '' D ⊆ ball 0 (2*R+1) := by
  intro T
  let U := cutChart L c
  have he (y : E) : T y = U y - U x := by
    change L y + -L x = L y+c - (L x+c)
    rw [add_sub_add_right_eq_sub,sub_eq_add_neg]
  refine ⟨by rw [he,sub_self],?_,?_⟩
  · intro y hy
    have hy' : y + U x ∈ ball (U x) s := by
      simpa only [mem_ball,dist_eq_norm,add_sub_cancel_right,sub_zero] using hy
    obtain ⟨w,hw,hw'⟩ := hi hy'
    refine ⟨w,hw,?_⟩
    change U w = y + U x at hw'
    rw [he,hw',add_sub_cancel_right]
  rintro _ ⟨y,hy,rfl⟩
  have hy' : dist (U y) 0 ≤ R := mem_closedBall.mp (ho (mem_image_of_mem _ hy))
  have hx' : dist (U x) 0 ≤ R := mem_closedBall.mp (ho (mem_image_of_mem _ hx))
  rw [mem_ball_zero_iff,he,← dist_eq_norm]
  linarith [dist_triangle_right (U y) (U x) 0]
end P21481
