import P21481.ChartSmallBound
import P21481.Graph
open MeasureTheory Set Metric Filter Topology
open scoped ENNReal Pointwise RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
open TopologicalSpace

theorem chart_inner_dist {f : E → ℝ} (hc : ConvexOn ℝ univ f) (hn : ∀ x, 0 ≤ f x)
    (hz : f 0 = 0) {t b : ℝ} (ht : 0 < t) (hb : 0 < b)
    (he : diam (sectionAt univ f t) * b = t)
    {x y : E} (hx : ‖x‖ ≤ 1/2) (hy : ‖y‖ ≤ 1/2) :
    dist (f (b • x)/t) (f (b • y)/t) ≤ 2 * dist x y := by
  have aux (x y : E) (h : ‖x‖ ≤ 1/2) : f (b • x)/t - f (b • y)/t ≤ 2 * dist x y := by
    obtain ⟨p,hp⟩ := slopes_nonempty isOpen_univ hc (mem_univ (b • x))
    have hu : ‖p‖ ≤ t / (b/2) := by
      refine slope_norm_le_osc_div (by positivity) ht.le (subset_univ _) ?_ hp
      intro z hz'
      have hnorm : ‖z‖ ≤ b := by
        have hh := norm_le_norm_sub_add z (b • x)
        rw [norm_smul,Real.norm_of_nonneg hb.le] at hh
        rw [mem_closedBall,dist_eq_norm] at hz'
        nlinarith
      have hi := (chart_small_bound hc hn hz ht
        ((mul_le_mul_of_nonneg_left hnorm diam_nonneg).trans_eq he)).2
      rw [div_le_iff₀ ht,one_mul] at hi
      linarith [hn (b • x)]
    have hi := hp (b • y) (mem_univ _)
    rw [inner_sub_right] at hi
    have hh := (real_inner_le_norm p (b • x - b • y)).trans
      (mul_le_mul_of_nonneg_right hu (norm_nonneg _))
    rw [inner_sub_right,← smul_sub,norm_smul,Real.norm_of_nonneg hb.le] at hh
    rw [← sub_div,div_le_iff₀ ht,dist_eq_norm]
    have eq : t / (b/2) * (b * ‖x-y‖) = 2 * ‖x-y‖ * t := by field_simp
    linarith
  rw [Real.dist_eq,abs_le]
  exact ⟨by linarith [aux y x hy,dist_comm x y],aux x y hx⟩

end P21481
