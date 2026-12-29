import P21481.Sections
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
open Set Metric Filter Topology
open scoped Pointwise
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {D : Set E} {u : E → ℝ}

theorem section_diam_scale (hn : ∀ z ∈ D, 0 ≤ u z)
    (hk : ∀ t : ℝ, 0 < t → IsCompact (sectionAt D u t)) {s t : ℝ}
    (ht : 0 < t) (hs : t ≤ s) :
    diam (sectionAt D u s) ≤ (s/t)*diam (sectionAt D u t) := by
  have hv := (one_le_div ht).mpr hs
  have hh := sectionAt_subset_smul (t:=t) hn hv
  rw [div_mul_cancel₀ _ ht.ne'] at hh
  have hc : IsCompact ((s/t) • sectionAt D u t) :=
    (hk t ht).image (continuous_const.smul continuous_id)
  have H := diam_mono hh hc.isBounded
  rwa [diam_smul₀,Real.norm_of_nonneg (zero_le_one.trans hv)] at H

theorem section_diam_continuous (hn : ∀ z ∈ D, 0 ≤ u z)
    (hk : ∀ t : ℝ, 0 < t → IsCompact (sectionAt D u t)) :
    ContinuousOn (fun t => diam (sectionAt D u t)) (Ioi (0:ℝ)) := by
  let f := fun t => diam (sectionAt D u t)
  have hm {t s : ℝ} (hs : 0 < s) (hts : t ≤ s) : f t ≤ f s :=
    diam_mono (sectionAt_mono hts) (hk s hs).isBounded
  intro t ht
  change 0 < t at ht
  have hq : Tendsto (fun s => s/t * f t) (𝓝 t) (𝓝 (f t)) := by
    simpa only [div_self ht.ne',one_mul,id_eq] using!
      (tendsto_id (α:=ℝ) (x:=𝓝 t) |>.div_const t |>.mul_const (f t))
  have hc : Tendsto (fun _ : ℝ => f t) (𝓝 t) (𝓝 (f t)) := tendsto_const_nhds
  apply ContinuousAt.continuousWithinAt
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (show Tendsto _ _ (𝓝 (f t)) by simpa only [min_self] using hq.min hc)
    (show Tendsto _ _ (𝓝 (f t)) by simpa only [max_self] using hq.max hc)
  · filter_upwards [lt_mem_nhds ht] with s hs
    rcases le_total t s with h|h
    · exact min_le_of_right_le (hm hs h)
    apply min_le_of_left_le
    have he : f t ≤ t/s*f s := section_diam_scale hn hk hs h
    rw [div_mul_eq_mul_div,div_le_iff₀ ht]
    rw [div_mul_eq_mul_div,le_div_iff₀ hs] at he
    linarith
  filter_upwards [lt_mem_nhds ht] with s hs
  rcases le_total t s with h|h
  · exact le_max_of_le_left (section_diam_scale hn hk ht h)
  exact le_max_of_le_right (hm ht h)
end P21481
