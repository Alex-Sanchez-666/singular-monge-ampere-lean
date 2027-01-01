import P21481.PlaneSectionWitness
open Set Metric Filter Topology Real
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {f : E → ℝ}

theorem plane_section_lower_limit [FiniteDimensional ℝ E]
    (hc : ConvexOn ℝ univ f) (hd : Differentiable ℝ f) (hn : ∀ x, 0 ≤ f x)
    (x : E) {a : ℝ} (ha : 0 < a) (hx : ‖x‖ = a)
    (hl : ∀ s : ℝ, Tendsto (fun t : ℝ => f (√(t*log t) • s • x)/t) atTop (𝓝 (s^2)))
    {b : ℝ} (hb : b < 4/a) :
    ∀ᶠ t in atTop, b < diam (sectionAt univ f t)/√(t/log t) := by
  let X := fun t : ℝ => √(t*log t) • x
  obtain ⟨y,hy,hy'⟩ := plane_section_witness hc hd hn X (fun s => by
    unfold X; simp_rw [smul_comm s (√(_*log _))]; exact hl s)
  obtain ⟨z,hz,hz'⟩ := plane_section_witness hc hd hn (fun t => -X t) (fun s => by
    unfold X; simp_rw [smul_neg,smul_comm s (√(_*log _))]
    simpa only [neg_smul,smul_neg,neg_sq] using hl (-s))
  have hb' : b*a < 2+2 := by linarith [(lt_div_iff₀ ha).mp hb]
  filter_upwards [eventually_gt_atTop 1,hy,hz,(hy'.add hz').eventually (lt_mem_nhds hb')]
    with t ht h1 h2 h3
  have ht' := zero_lt_one.trans ht
  have hl' := Real.log_pos ht
  have hcomp : IsCompact (sectionAt univ f t) :=
    sectionAt_isCompact one_pos ht'.le (subset_univ _)
      ((hc.continuousOn isOpen_univ).mono (subset_univ _))
  change b*a < ⟪y t,X t⟫/t + ⟪z t,-X t⟫/t at h3
  rw [inner_neg_right,← add_div,← sub_eq_add_neg,← inner_sub_left] at h3
  have h4 := ((lt_div_iff₀ ht').mp h3).trans_le (real_inner_le_norm _ _)
  rw [← dist_eq_norm,show ‖X t‖ = √(t*log t)*a by
    unfold X; rw [norm_smul,hx,Real.norm_of_nonneg (sqrt_nonneg _)]] at h4
  apply (lt_div_iff₀ (by positivity : 0 < √(t/log t))).mpr
  apply lt_of_lt_of_le _ (dist_le_diam_of_mem hcomp.isBounded h1 h2)
  apply lt_of_mul_lt_mul_right _ (show 0 ≤ √(t*log t)*a by positivity)
  exact lt_of_eq_of_lt (by rw [show b*√(t/log t)*(√(t*log t)*a) = b*a*(√(t*log t)*√(t/log t)) by ring,plane_section_units ht]) h4
end P21481
