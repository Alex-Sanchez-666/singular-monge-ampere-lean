import P21481.DiameterOfSphereBound
open MeasureTheory Set Metric Filter Topology
open scoped ENNReal Pointwise RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
open TopologicalSpace

theorem sphere_power_window [Nontrivial E] {f : E → ℝ} (hc : ConvexOn ℝ univ f)
    (hn : ∀ x, 0 ≤ f x) (hz : f 0 = 0)
    (hl : ∀ δ > (0:ℝ), ∀ᶠ t in atTop, t^(1/2-δ) ≤ diam (sectionAt univ f t))
    (hu : ∀ δ > (0:ℝ), ∀ᶠ t in atTop, diam (sectionAt univ f t) ≤ t^(1/2+δ)) :
    (∀ p : ℝ, 0 < p → p < 2 → ∀ᶠ R in atTop, R^p < sphereMaximum f R) ∧
    ∀ p : ℝ, 2 < p → ∀ᶠ R in atTop, sphereMaximum f R ≤ R^p := by
  constructor
  · intro p hp hp'
    let δ := (2-p)/(4*p)
    have hδ : 0 < δ := div_pos (by linarith) (by positivity)
    have hg : 0 < p*(1/2-δ)+1-p := by
      have he : p*δ = (2-p)/4 := by unfold δ; field_simp
      linarith
    filter_upwards [eventually_gt_atTop 0,(tendsto_rpow_atTop hp).eventually (hl δ hδ),
      (tendsto_rpow_atTop hg).eventually (eventually_gt_atTop 4)] with R hr hd h
    have ht := Real.rpow_pos_of_pos hr p
    by_contra! hm
    have hh := (mul_le_mul_of_nonneg_right hd hr.le).trans (diameter_of_sphere_bound hc hr ht hm)
    rw [← Real.rpow_mul hr.le] at hh
    rw [Real.rpow_sub hr,Real.rpow_add hr,Real.rpow_one,lt_div_iff₀ ht] at h
    exact h.not_ge hh
  intro p hp
  have hp' : 0 < p := by linarith
  let δ := (p-2)/(4*p)
  have hδ : 0 < δ := div_pos (by linarith) (by positivity)
  have hg : p*(1/2+δ)+1 ≤ p := by
    have he : p*δ = (p-2)/4 := by unfold δ; field_simp
    linarith
  filter_upwards [eventually_gt_atTop 1,(tendsto_rpow_atTop hp').eventually (hu δ hδ)] with R hr hd
  have hr' := zero_lt_one.trans hr
  have ht := Real.rpow_pos_of_pos hr' p
  obtain ⟨x,hx,hm⟩ := scaled_sphere_maximizer (continuousOn_univ.mp
    (hc.continuousOn isOpen_univ)) R
  have hi : diam (sectionAt univ f (R^p)) * ‖R • x‖ ≤ R^p := by
    rw [norm_smul,Real.norm_of_nonneg hr'.le,hx,mul_one]
    have hh := Real.rpow_le_rpow_of_exponent_le hr.le hg
    rw [Real.rpow_add hr',Real.rpow_one,Real.rpow_mul hr'.le] at hh
    exact (mul_le_mul_of_nonneg_right hd hr'.le).trans hh
  have h := (chart_small_bound hc hn hz ht hi).2
  rwa [div_le_iff₀ ht,one_mul,hm hr'] at h

end P21481
