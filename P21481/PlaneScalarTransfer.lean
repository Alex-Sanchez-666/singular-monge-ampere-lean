import P21481.PlaneNaturalScale
open Filter Topology
namespace P21481

theorem plane_scalar_transfer {M A : ℝ → ℝ} {b d : ℝ} (hb : 0 < b)
    (hm : ∀ᶠ R in atTop, 0 < M R)
    (hg : Tendsto (fun R => Real.log (M R)/Real.log R) atTop (𝓝 2))
    (ha : Tendsto (fun P => A P/Real.log P) atTop (𝓝 (2*b)))
    (hs : Tendsto (fun R => (M R/R)/R*A (M R/R)) atTop (𝓝 d)) :
    Tendsto (fun R => Real.log R/R^2*M R) atTop (𝓝 (d/(2*b))) := by
  obtain ⟨ht,hl⟩ := plane_natural_scale hm hg
  have he := (ha.comp ht).mul hl
  rw [mul_one] at he
  have hp := (ha.comp ht).eventually (lt_mem_nhds (show (0:ℝ) < 2*b by positivity))
  apply (hs.div he (by positivity)).congr'
  filter_upwards [eventually_gt_atTop 1,ht.eventually (eventually_gt_atTop 1),hp]
    with R hR hP hA
  have hr := Real.log_pos hR
  have hpr := Real.log_pos hP
  change 0 < A (M R/R)/Real.log (M R/R) at hA
  have hpos : 0 < A (M R/R) := by simpa using (lt_div_iff₀ hpr).mp hA
  have hr' := zero_lt_one.trans hR
  change (M R/R)/R*A (M R/R)/(A (M R/R)/Real.log (M R/R) *
    (Real.log (M R/R)/Real.log R)) = _
  field_simp
end P21481
