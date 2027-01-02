import P21481.SectionChartContraction
import P21481.CutNormalization
import P21481.JohnCoordinates
import P21481.SectionUniformCut
import P21481.SectionUniformInner
open MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {D A : Set E} {u f : E → ℝ} {x z p : E} {h r s R a b : ℝ}

theorem section_chart_holder (L : E ≃ₗ[ℝ] E) (c : E) {H : ℝ}
    (hi : ball (0:E) 1 ⊆ cutChart L c '' D) (he : D ⊆ ball x r)
    (hH : 0 ≤ H) (hf : ∀ y ∈ D, ∀ w ∈ D, |f y - f w| ≤ H * Real.sqrt ‖y-w‖) :
    let T := cutChart L c
    ∀ y ∈ T '' D, ∀ w ∈ T '' D, |f (T.symm y) - f (T.symm w)| ≤
      H * Real.sqrt (4*r) * Real.sqrt ‖y-w‖ := by
  intro T y hy w hw
  have hs : ∀ z ∈ T '' D, T.symm z ∈ D := by
    rintro _ ⟨t,ht,rfl⟩
    simpa using ht
  have hr : 0 < r := (show 0 ≤ dist (T.symm 0) x from dist_nonneg).trans_lt
    (mem_ball.mp (he (hs _ (hi (mem_ball_self one_pos)))))
  apply (hf _ (hs _ hy) _ (hs _ hw)).trans
  rw [mul_assoc,← Real.sqrt_mul (by positivity : 0 ≤ 4*r)]
  exact mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (section_chart_contraction L c hi he y w)) hH
end P21481
