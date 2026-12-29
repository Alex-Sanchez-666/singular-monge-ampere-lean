import P21481.JohnCoordinates
import P21481.Sections
open Set Metric
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem section_john {u : E → ℝ} {R t : ℝ} (hr : 0 < R) (ht : 0 < t)
    (hu : ContinuousOn u (closedBall 0 R)) (hn : ∀ z ∈ closedBall (0:E) R, 0 ≤ u z) :
    let K := sectionAt (closedBall (0:E) R) u t
    let d := (Module.finrank ℝ E : ℝ)
    ∃ L : E ≃ₗ[ℝ] E, ∃ c : E, ‖c‖ ≤ d ∧ closedBall c 1 ⊆ L ⁻¹' K ∧
      L ⁻¹' K ⊆ closedBall c d ∧ L ⁻¹' K ⊆ closedBall (0:E) (2*d) := by
  have hb : closedBall (0:E) (t/R) ⊆ sectionAt (closedBall (0:E) R) u t := by
    intro y hy z hz
    have hy' : ‖y‖ ≤ t/R := by simpa using hy
    have hz' : ‖z‖ ≤ R := by simpa using hz
    have hi := (real_inner_le_norm y z).trans
      ((mul_le_mul_of_nonneg_left hz' (norm_nonneg y)).trans ((le_div_iff₀ hr).mp hy'))
    linarith [hn z hz]
  obtain ⟨L,c,hc,hi,ho⟩ := john_coordinates
    (sectionAt_isCompact hr ht.le (Subset.refl _) hu) (sectionAt_convex _ _ _)
    (hb (mem_closedBall_self (div_pos ht hr).le)) (div_pos ht hr) hb
  refine ⟨L,c,hc,hi,ho,?_⟩
  intro z hz
  have he := ho hz
  rw [mem_closedBall] at he ⊢
  linarith [dist_triangle z c 0,dist_zero_right c]
end P21481
