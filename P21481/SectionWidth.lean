import P21481.ZeroCone
open Set Metric
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [ProperSpace E] {D : Set E} {u : E → ℝ}

/-- The normalized sections K_t/t eventually contain a translate of
every fixed closed ball if the polar cone has interior. -/
theorem section_contains_translate (hD : IsCompact D)
    (hc : ContinuousOn u D) (hn : ∀ z ∈ D, 0 ≤ u z)
    {v : E} {r : ℝ} (hr : 0 < r)
    (hpolar : ∀ y ∈ closedBall v r, ∀ z ∈ D, u z = 0 → ⟪y,z⟫ ≤ 0)
    {R : ℝ} (hR : 0 < R) :
    ∃ c : E, ∃ δ > 0, ∀ t ∈ Ioc 0 δ, ∀ w : E, ‖w‖ ≤ R →
      t • (c + w) ∈ sectionAt D u t := by
  let a := R / r
  have ha : 0 < a := div_pos hR hr
  have hpa : ∀ y ∈ closedBall (a • v) R, ∀ z ∈ D, u z = 0 → ⟪y,z⟫ ≤ 0 := by
    intro y hy z hz hu
    have hm : a⁻¹ • y ∈ closedBall v r := by
      rw [mem_closedBall, dist_eq_norm] at hy ⊢
      have he : a⁻¹ • y - v = a⁻¹ • (y - a • v) := by
        rw [smul_sub, inv_smul_smul₀ ha.ne']
      rw [he, norm_smul, Real.norm_of_nonneg (inv_pos.mpr ha).le]
      exact (mul_le_mul_of_nonneg_left hy (inv_pos.mpr ha).le).trans_eq
        (by unfold a; field_simp)
    have h := hpolar _ hm z hz hu
    rw [real_inner_smul_left] at h
    exact nonpos_of_mul_nonpos_right h (inv_pos.mpr ha)
  obtain ⟨δ,hδ,H⟩ := zero_cone_uniform hD (isCompact_closedBall _ _) hc hn hpa one_pos
  refine ⟨a • v,δ,hδ,?_⟩
  intro t ht w hw
  have hh := H t ht (a • v + w) (by simpa [mem_closedBall,dist_eq_norm] using hw)
  rwa [one_mul] at hh

omit [ProperSpace E] in
/-- Any enclosing strip has half-width at least R t. -/
theorem section_strip_width {c e : E} {t R l b : ℝ} (hR : 0 < R) (he : ‖e‖ = 1)
    (hball : ∀ w : E, ‖w‖ ≤ R → t • (c + w) ∈ sectionAt D u t)
    (hstrip : ∀ y ∈ sectionAt D u t, |⟪y,e⟫ - b| ≤ l) :
    R*t ≤ l := by
  have hnorm : ‖R • e‖ ≤ R := by rw [norm_smul,he,mul_one,Real.norm_of_nonneg hR.le]
  have h₁ := (abs_le.mp (hstrip _ (hball (R • e) hnorm))).2
  have h₂ := (abs_le.mp (hstrip _ (hball (-(R • e)) (by rwa [norm_neg])))).1
  simp only [real_inner_smul_left,inner_add_left,inner_neg_left,
    real_inner_self_eq_norm_sq,he] at h₁ h₂
  linarith

/-- The shortest-axis estimate, using only the enclosing strip of
the John normalization. The direction and center may vary with t. -/
theorem shortest_axis_growth (hD : IsCompact D)
    (hc : ContinuousOn u D) (hn : ∀ z ∈ D, 0 ≤ u z)
    {v : E} {r : ℝ} (hr : 0 < r)
    (hpolar : ∀ y ∈ closedBall v r, ∀ z ∈ D, u z = 0 → ⟪y,z⟫ ≤ 0)
    {d : ℝ} (hd : 0 < d) {l : ℝ → ℝ}
    (hstrip : ∀ t > 0, ∃ e : E, ‖e‖ = 1 ∧ ∃ b : ℝ,
      ∀ y ∈ sectionAt D u t, |⟪y,e⟫ - b| ≤ d * l t) :
    Filter.Tendsto (fun t => l t / t) (nhdsWithin 0 (Ioi 0)) Filter.atTop := by
  apply Filter.tendsto_atTop.2
  intro B
  let R := d * max B 1
  have hR : 0 < R := mul_pos hd (lt_of_lt_of_le one_pos (le_max_right _ _))
  obtain ⟨c,δ,hδ,H⟩ := section_contains_translate hD hc hn hr hpolar hR
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hδ)]
    with t ht htδ
  have ht0 : 0 < t := ht
  obtain ⟨e,he,b,hb⟩ := hstrip t ht0
  have h := section_strip_width hR he (H t ⟨ht0,le_of_lt htδ⟩) hb
  unfold R at h
  rw [mul_assoc] at h
  exact (le_max_left B 1).trans ((le_div_iff₀ ht0).mpr (le_of_mul_le_mul_left h hd))

end P21481
