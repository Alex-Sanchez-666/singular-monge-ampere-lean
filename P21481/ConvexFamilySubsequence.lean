import P21481.ConvexFamilyBound
import P21481.BoundedFamilyAscoli
import P21481.CylinderLimitOfProfiles
import P21481.ErrorAscoli
open MeasureTheory Set Metric Filter Topology TopologicalSpace
open scoped ENNReal Pointwise RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

theorem convex_family_subsequence (F : ℕ → E → ℝ) (hc : ∀ i, ConvexOn ℝ univ (F i))
    (hn : ∀ i x, 0 ≤ F i x) (hb : ∀ x, BddAbove (range fun i => F i x)) :
    ∃ (φ : ℕ → ℕ), StrictMono φ ∧ ∃ Z : E → ℝ,
      TendstoLocallyUniformly (F ∘ φ) Z atTop := by
  refine bounded_family_ascoli F ?_ hn hb
  intro x
  obtain ⟨M,hM,hu⟩ := convex_family_bound F hc hb _ (isCompact_closedBall x 2)
  have hle (i : ℕ) (y : E) (hy : dist y x ≤ 1) (z : E) :
      F i y - F i z ≤ M * dist z y := by
    obtain ⟨p,hp⟩ := slopes_nonempty isOpen_univ (hc i) (mem_univ y)
    have hnorm : ‖p‖ ≤ M := by
      have hosc (w : E) (hw : w ∈ closedBall y 1) : F i w - F i y ≤ M := by
        have hdist := mem_closedBall.mp hw
        have hmem : w ∈ closedBall x 2 :=
          mem_closedBall.mpr ((dist_triangle w y x).trans (by linarith))
        exact (sub_le_self _ (hn i y)).trans (hu i w hmem)
      simpa using slope_norm_le_osc_div one_pos hM.le (subset_univ _) hosc hp
    have hi := (real_inner_le_norm p (y-z)).trans
      (mul_le_mul_of_nonneg_right hnorm (norm_nonneg _))
    rw [← dist_eq_norm,dist_comm] at hi
    have hs := hp z (mem_univ _)
    rw [← neg_sub y z,inner_neg_right] at hs
    linarith
  rw [Metric.equicontinuousAt_iff_right]
  intro ε hε
  filter_upwards [ball_mem_nhds x one_pos,ball_mem_nhds x (div_pos hε hM)] with y hy hδ
  intro i
  have h := (lt_div_iff₀ hM).mp (mem_ball.mp hδ)
  have h1 := hle i y (mem_ball.mp hy).le x
  rw [dist_comm x y] at h1
  have h2 := hle i x (by simp) y
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith

end P21481
