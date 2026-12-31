import P21481.ConvexRegions
open Set Metric
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]


theorem upper_annulus_slope_gap {F : E → ℝ} (hc : ConvexOn ℝ univ F) {e : E}
    (hen : ‖e‖ = 1)
    (h : ∀ x : E, x ≠ 0 → 0 ≤ ⟪e,x⟫ → ∀ p ∈ slopes univ F x, 0 < ⟪e,p⟫) :
    ∃ c > (0:ℝ), ∀ x : E, 1/2 ≤ ‖x‖ → ‖x‖ ≤ 2 → 0 ≤ ⟪e,x⟫ →
      ∀ p ∈ slopes univ F x, c ≤ ⟪e,p⟫ := by
  let A := closedBall (0:E) 2 ∩ {x : E | 1/2 ≤ ‖x‖} ∩ {x : E | 0 ≤ ⟪e,x⟫}
  have hk : IsCompact A := ((isCompact_closedBall (0:E) 2).inter_right
    (isClosed_le continuous_const continuous_norm)).inter_right
      (isClosed_le continuous_const (continuous_const.inner continuous_id))
  have hf := continuousOn_univ.mp (hc.continuousOn isOpen_univ)
  have hr := isCompact_slopeRegion_of_lt (by norm_num : (2:ℝ) < 3) (subset_univ _)
    (hf.continuousOn)
  let K := {z : E × E | z.2 ∈ restrictedSlopes A univ F z.1}
  have hK : IsCompact K := (hk.prod hr).of_isClosed_subset
    (isClosed_restrictedSlopes_graph hk.isClosed hf.continuousOn) (by
      intro z hz
      exact ⟨hz.1,z.1,by simpa using hz.1.1.1,hz.2⟩)
  obtain ⟨p,hp⟩ := slopes_nonempty isOpen_univ hc (mem_univ e)
  have he : e ∈ A := by
    norm_num [A,hen,real_inner_self_eq_norm_sq]
  obtain ⟨z,hz,hmin⟩ := hK.exists_isMinOn ⟨(e,p),he,hp⟩
    (continuous_const.inner continuous_snd : Continuous (fun z : E × E => ⟪e,z.2⟫)).continuousOn
  have hn : z.1 ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2) hz.1.1.2)
  refine ⟨_,h _ hn hz.1.2 _ hz.2,?_⟩
  intro x hl hu hm y hy
  exact hmin (show (x,y) ∈ K from ⟨⟨⟨by simpa using hu,hl⟩,hm⟩,hy⟩)

end P21481
