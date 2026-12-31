import P21481.GradientSlope
import P21481.Restriction
open MeasureTheory Metric Set Filter Topology
open scoped RealInnerProductSpace ENNReal
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {u : E → ℝ} {v : ℝ}

theorem section_interior_has_rank [FiniteDimensional ℝ E] (hc : ConvexOn ℝ univ u)
    (h0 : u 0 = 0) {y : E} (hy : y ∈ interior (sectionAt univ u v)) :
    ∃ x, y ∈ slopes univ u x := by
  obtain ⟨r,hr,hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (mem_interior_iff_mem_nhds.mp hy)
  let R := max 0 (v / r) + 1
  have hp : 0 < R := by unfold R; linarith [le_max_left (0:ℝ) (v/r)]
  have hu := (hc.continuousOn isOpen_univ).mono (subset_univ (closedBall (0:E) R))
  obtain ⟨x,hx,hm⟩ := (isCompact_closedBall (0:E) R).exists_isMaxOn
    ⟨0,mem_closedBall_self hp.le⟩ ((continuous_const.inner continuous_id).continuousOn.sub hu :
      ContinuousOn (fun z => ⟪y,z⟫ - u z) (closedBall (0:E) R))
  have hi : ‖x‖ < R := by
    by_cases hz : x = 0
    · simpa [hz] using hp
    have hx' := norm_pos_iff.mpr hz
    have hq : y + (r/‖x‖) • x ∈ closedBall y r := by
      rw [mem_closedBall,dist_eq_norm,add_sub_cancel_left,norm_smul,
        Real.norm_of_nonneg (by positivity),div_mul_cancel₀ _ hx'.ne']
    have hh := hs hq x (mem_univ _)
    rw [inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq,
      sq,← mul_assoc,div_mul_cancel₀ _ hx'.ne'] at hh
    have ha : ⟪y,(0:E)⟫ - u 0 ≤ ⟪y,x⟫ - u x := hm (mem_closedBall_self hp.le)
    rw [h0,inner_zero_right] at ha
    have hb : ‖x‖ ≤ v/r := (le_div_iff₀ hr).mpr (by linarith)
    unfold R
    linarith [le_max_right (0:ℝ) (v/r)]
  refine ⟨x,?_⟩
  have hx' : x ∈ interior (closedBall (0:E) R) :=
    interior_maximal ball_subset_closedBall isOpen_ball (mem_ball_zero_iff.mpr hi)
  rw [← slopes_restrict hc (subset_univ _) hx']
  intro z hz
  have h : ⟪y,z⟫ - u z ≤ ⟪y,x⟫ - u x := hm hz
  rw [inner_sub_right]
  linarith

end P21481
