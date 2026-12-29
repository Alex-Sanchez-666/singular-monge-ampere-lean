import P21481.Transport
import P21481.ConvexRegions
open MeasureTheory Metric Set Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {u : E → ℝ}

theorem rank_ball_lipschitz (hc : ConvexOn ℝ (ball (0:E) 1) u)
    {r : ℝ} (hr : r < 1) : ∃ C, LipschitzOnWith C u (ball (0:E) r) := by
  obtain ⟨C,hC,H⟩ := (unitBall_slopeRegion_compact hc hr).isBounded.exists_pos_norm_le
  have hh (x : E) (hx : x ∈ ball (0:E) r) (y : E) (hy : y ∈ ball (0:E) r) :
      u x - u y ≤ C * dist x y := by
    obtain ⟨p,hp⟩ := slopes_nonempty isOpen_ball hc (ball_subset_ball hr.le hx)
    have hb := H p ⟨x,(show ‖x‖ < r by simpa using hx).le,hp⟩
    have hs := hp y (ball_subset_ball hr.le hy)
    rw [dist_eq_norm]
    have hi := (real_inner_le_norm p (x-y)).trans (mul_le_mul_of_nonneg_right hb (norm_nonneg _))
    rw [inner_sub_right] at hi hs
    linarith
  refine ⟨⟨C,hC.le⟩,LipschitzOnWith.of_dist_le_mul ?_⟩
  intro x hx y hy
  rw [Real.dist_eq]
  change |u x - u y| ≤ C * dist x y
  have h := hh y hy x hx
  rw [dist_comm] at h
  exact abs_le.mpr ⟨by linarith,hh x hx y hy⟩

variable [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

theorem rank_differentiable_ae (hc : ConvexOn ℝ (ball (0:E) 1) u) :
    ∀ᵐ x ∂rankLaw μ, DifferentiableAt ℝ u x := by
  have H (r : ℚ) : ∀ᵐ x ∂μ, (r:ℝ) < 1 → x ∈ ball (0:E) (r:ℝ) →
      DifferentiableAt ℝ u x := by
    by_cases hr : (r:ℝ) < 1
    · obtain ⟨_,hl⟩ := rank_ball_lipschitz hc hr
      filter_upwards [hl.ae_differentiableWithinAt_of_mem (μ:=μ)] with x hx _ hm
      exact (hx hm).differentiableAt (isOpen_ball.mem_nhds hm)
    exact Eventually.of_forall fun _ h => (hr h).elim
  have ht : singularRadialMeasure μ ≪ μ := withDensity_absolutelyContinuous _ _
  filter_upwards [ae_restrict_of_ae (s:=ball (0:E) 1) (ht.ae_le (ae_all_iff.mpr H)),
    show ∀ᵐ x ∂rankLaw μ, x ∈ ball (0:E) 1 from ae_restrict_mem measurableSet_ball] with x hx hm
  obtain ⟨r,hr,hr'⟩ := exists_rat_btwn (mem_ball.mp hm)
  exact hx r hr' (mem_ball.mpr hr)
end P21481
