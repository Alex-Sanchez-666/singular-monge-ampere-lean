import P21481.RankOneDiameterLower
import P21481.PowerUpperOfLog
import P21481.SplitDiameterLogUpper
import P21481.SectionPlaneRotation
open MeasureTheory Set Metric Filter Topology
open scoped ENNReal Pointwise RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]


theorem plane_slope_height {f : E → ℝ} (hc : ConvexOn ℝ univ f) (hn : ∀ z, 0 ≤ f z)
    (hg : Tendsto (fun r => Real.log (sphereMaximum f r)/Real.log r) atTop (𝓝 2))
    (T : ℝ) :
    ∃ K > (0:ℝ), ∀ x : E, T ≤ K*(1+‖x‖)^3 ∧
      slopes univ f x ⊆ sectionAt univ f (K*(1+‖x‖)^3) := by
  have he : ∀ᶠ r : ℝ in atTop, 1 < r ∧ Real.log (sphereMaximum f r)/Real.log r < 3 :=
    (eventually_gt_atTop 1).and (hg.eventually (gt_mem_nhds (by norm_num : (2:ℝ) < 3)))
  obtain ⟨R,hR⟩ := eventually_atTop.1 he
  obtain ⟨B,hB⟩ := (isCompact_closedBall (0:E) R).exists_bound_of_continuousOn
    ((hc.continuousOn isOpen_univ).mono (subset_univ _))
  let K := max 8 (max B T)
  have hk : 8 ≤ K := le_max_left _ _
  have hb : B ≤ K := (le_max_left _ T).trans (le_max_right _ _)
  have ht : T ≤ K := (le_max_right B _).trans (le_max_right _ _)
  have hk0 : 0 < K := by linarith
  refine ⟨K,hk0,?_⟩
  intro x
  have hk' : K ≤ K*(1+‖x‖)^3 :=
    le_mul_of_one_le_right hk0.le (one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg x)))
  refine ⟨ht.trans hk',?_⟩
  have hxx : f (x+x) ≤ K*(1+‖x‖)^3 := by
    by_cases h : ‖x+x‖ ≤ R
    · have h' := hB (x+x) (mem_closedBall_zero_iff.mpr h)
      rw [Real.norm_eq_abs] at h'
      exact (le_abs_self _).trans (h'.trans (hb.trans hk'))
    have hr := (hR _ (lt_of_not_ge h).le)
    have h1 := (div_lt_iff₀ (Real.log_pos hr.1)).mp hr.2
    have hx : f (x+x) ≤ sphereMaximum f ‖x+x‖ :=
      le_csSup ((isCompact_sphere (0:E) _).bddAbove_image
        ((hc.continuousOn isOpen_univ).mono (subset_univ _)))
        (mem_image_of_mem _ (mem_sphere_zero_iff_norm.mpr rfl))
    by_cases hz : 0 < sphereMaximum f ‖x+x‖
    · have h2 : sphereMaximum f ‖x+x‖ ≤ ‖x+x‖^3 := by
        apply (Real.log_le_log_iff hz (pow_pos (zero_lt_one.trans hr.1) 3)).mp
        rw [Real.log_pow]
        norm_num
        exact h1.le
      have h3 : ‖x+x‖ ≤ 2*(1+‖x‖) := by linarith [norm_add_le x x]
      refine (hx.trans h2).trans ((pow_le_pow_left₀ (norm_nonneg _) h3 3).trans ?_)
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (by norm_num; exact hk) (by positivity)
    exact (hx.trans (le_of_not_gt hz)).trans (by positivity)
  intro y hy z hz
  have hh := hy (x+x) (mem_univ _)
  rw [add_sub_cancel_left] at hh
  have hs := hy z hz
  rw [inner_sub_right] at hs
  linarith [hn x]
end P21481
