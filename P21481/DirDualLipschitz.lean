import P21481.DirPrimal
open MeasureTheory Metric Set Filter Topology
open scoped RealInnerProductSpace ENNReal NNReal
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {K S : Set E} {h u : E → ℝ} {L : ℝ≥0}

omit [FiniteDimensional ℝ E] in
theorem dir_support_attained (hk : IsCompact K) (hne : K.Nonempty)
    {y : E} (hy : y ≠ 0) :
    ∃ x ∈ K, x ∉ interior K ∧ dirSupport K y = ⟪x,y⟫ := by
  obtain ⟨x,hx,hp,he⟩ := dir_maximizer hk hne (u:=fun _ => 0) continuousOn_const y
  refine ⟨x,hx,?_,by simpa only [dirSupport,sub_zero] using he⟩
  intro hi
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hi)
  have h := slope_norm_le_osc_div (half_pos hr) (le_refl (0:ℝ))
    ((closedBall_subset_ball (half_lt_self hr)).trans hs) (fun _ _ => by simp) hp
  rw [zero_div] at h
  exact (norm_pos_iff.mpr hy).not_ge h

omit [FiniteDimensional ℝ E] in
theorem dir_excess_nonneg [Nontrivial E] (hk : IsCompact K) (hne : K.Nonempty)
    (hu : ContinuousOn u K) (hz : ∀ x ∈ K, x ∉ interior K → u x = 0) (y : E) :
    dirSupport K y ≤ openConjugate K u y := by
  have he : ∃ x ∈ K, x ∉ interior K ∧ dirSupport K y = ⟪x,y⟫ := by
    by_cases hy : y = 0
    · obtain ⟨w,hw⟩ := exists_ne (0:E)
      obtain ⟨x,hx,hi,_⟩ := dir_support_attained hk hne hw
      have : Nonempty K := hne.to_subtype
      exact ⟨x,hx,hi,by simp [hy,dirSupport,openConjugate]⟩
    exact dir_support_attained hk hne hy
  obtain ⟨x,hx,hi,he'⟩ := he
  rw [he']
  simpa only [hz x hx hi,sub_zero] using open_conjugate_lower (dir_finite hk hu) y hx

omit [FiniteDimensional ℝ E] in
theorem dir_dual_lipschitz (hk : IsCompact K) (hne : K.Nonempty)
    (hu : ContinuousOn u K) (hb : ∀ x ∈ K, ‖x‖ ≤ L) :
    LipschitzWith L (openConjugate K u) := by
  have aux (y z : E) : openConjugate K u y - openConjugate K u z ≤ L * dist y z := by
    obtain ⟨x,hx,_,he⟩ := dir_maximizer hk hne hu y
    rw [he,dist_eq_norm]
    have h := (real_inner_le_norm x (y-z)).trans
      (mul_le_mul_of_nonneg_right (hb x hx) (norm_nonneg _))
    rw [inner_sub_right] at h
    linarith [open_conjugate_lower (dir_finite hk hu) z hx]
  apply LipschitzWith.of_dist_le_mul
  intro y z
  rw [Real.dist_eq,abs_le]
  have h := aux z y
  rw [dist_comm z y] at h
  exact ⟨by linarith,aux y z⟩
end P21481
