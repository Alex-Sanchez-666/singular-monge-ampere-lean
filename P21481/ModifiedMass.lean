import P21481.ExteriorPenalty
open Set MeasureTheory Metric Filter Topology
open scoped RealInnerProductSpace ENNReal
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [μ.IsAddHaarMeasure]

theorem modified_exterior_mass {g : E → ℝ} (hg : ConvexOn ℝ univ g)
    {x : E} (hx : 1 < ‖x‖) {r : ℝ} (hr : 0 < r) :
    0 < μ (slopeImage univ (g + exteriorPenalty) (ball x r)) := by
  obtain ⟨p,c,hc,hs⟩ := penalty_support hx
  obtain ⟨q,hq⟩ := slopes_nonempty isOpen_univ hg (mem_univ x)
  let v := g + exteriorPenalty
  have hv : ConvexOn ℝ univ v := hg.add penalty_convex
  let H := c * r^2
  have hH : 0 < H := by unfold H; positivity
  let w := fun y => v y - 1 * (⟪q+p,y-x⟫ + (v x + H))
  have hw : ConvexOn ℝ univ w := affine_tilt_convex hv x (q+p) 1 (v x + H)
  have hwx : w x = -H := by simp [w]
  have hb : ∀ y ∈ frontier (ball x r), 0 ≤ w y := by
    rw [frontier_ball x hr.ne']
    intro y hy
    have hy' : ‖y-x‖ = r := by simpa [mem_sphere,dist_eq_norm] using hy
    have h := hs y
    rw [hy'] at h
    simp only [w,v,Pi.add_apply,inner_add_left,H]
    linarith only [hq y (mem_univ _),h]
  have hk : IsCompact (closure (ball x r)) := by
    rw [closure_ball x hr.ne']
    exact isCompact_closedBall _ _
  have hi := polar_subset_slopes hw (subset_univ _) hk
    ((hw.continuousOn isOpen_univ).mono (subset_univ _)) (mem_ball_self hr) hwx hH hb
  rw [← affine_tilt_mass μ univ (ball x r) (g + exteriorPenalty) x (q+p) 1 (v x + H)]
  apply lt_of_lt_of_le (measure_ball_pos μ (0:E) (show 0 < H/2/r by positivity))
  apply measure_mono
  apply Subset.trans _ hi
  intro u hu y hy
  rw [mem_ball,dist_zero_right] at hu
  rw [mem_ball,dist_eq_norm] at hy
  exact (real_inner_le_norm u (y-x)).trans
    ((mul_le_mul_of_nonneg_left hy.le (norm_nonneg u)).trans ((lt_div_iff₀ hr).mp hu).le)
end P21481
