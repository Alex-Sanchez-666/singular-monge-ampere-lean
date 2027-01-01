import P21481.PlaneRayGrowth
open Filter Topology
namespace P21481

theorem plane_inverse_limit {g X M q : ℝ → ℝ} (hs : ∀ x y, g x + X x*(y-x) ≤ g y)
    (hm : ∀ᶠ R in atTop, 0 < M R)
    (hg : ∀ a : ℝ, Tendsto (fun R => g (a*R)/M R) atTop (𝓝 (a^2)))
    (hi : ∀ p, X (q p) = p) (u : ℝ) :
    Tendsto (fun R => q (M R/R*u)/R) atTop (𝓝 (u/2)) := by
  have hmon : Monotone X := by
    intro x y h
    rcases h.eq_or_lt with rfl|hl
    · exact le_rfl
    apply (mul_le_mul_iff_left₀ (sub_pos.mpr hl)).mp
    linarith only [hs x y,hs y x]
  have hgap (a : ℝ) (ha : a ≠ u/2) :
      ∀ᶠ R in atTop, M R/R*u*(a*R-u/2*R) < g (a*R)-g (u/2*R) := by
    have ht : u*(a-u/2) < a^2-(u/2)^2 := by nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr ha)]
    filter_upwards [hm,eventually_gt_atTop 0,((hg a).sub (hg (u/2))).eventually
      (lt_mem_nhds ht)] with R hM hR h
    rw [← sub_div,lt_div_iff₀ hM] at h
    exact lt_of_eq_of_lt (by field_simp) h
  apply tendsto_order.2
  constructor
  · intro a ha
    filter_upwards [hgap a ha.ne,eventually_gt_atTop 0] with R h hR
    rw [lt_div_iff₀ hR]
    by_contra! hq
    have hx := hmon hq
    rw [hi] at hx
    have hh := mul_le_mul_of_nonneg_right hx
      (sub_nonneg.mpr (mul_le_mul_of_nonneg_right ha.le hR.le))
    linarith only [hh,h,hs (a*R) (u/2*R)]
  intro a ha
  filter_upwards [hgap a ha.ne',eventually_gt_atTop 0] with R h hR
  rw [div_lt_iff₀ hR]
  by_contra! hq
  have hx := hmon hq
  rw [hi] at hx
  have hh := mul_le_mul_of_nonneg_right hx
    (sub_nonneg.mpr (mul_le_mul_of_nonneg_right ha.le hR.le))
  linarith only [hh,h,hs (a*R) (u/2*R)]
end P21481
