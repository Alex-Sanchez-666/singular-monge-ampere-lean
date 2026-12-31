import P21481.EntirePotential
open Set Metric
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem half_ball_slopes_in_section {f : E → ℝ} {R M : ℝ} (hn : ∀ z, 0 ≤ f z)
    (hu : ∀ z ∈ ball (0:E) R, f z ≤ M) :
    slopeImage univ f (ball (0:E) (R/2)) ⊆ sectionAt univ f M := by
  rintro y ⟨x,hx,hy⟩ z hz
  have hxx : x+x ∈ ball (0:E) R := by
    rw [mem_ball_zero_iff]
    exact (norm_add_le x x).trans_lt (by linarith [mem_ball_zero_iff.mp hx])
  have hh := hy (x+x) (mem_univ _)
  rw [add_sub_cancel_left] at hh
  have hs := hy z hz
  rw [inner_sub_right] at hs
  linarith [hu _ hxx,hn x]

end P21481
