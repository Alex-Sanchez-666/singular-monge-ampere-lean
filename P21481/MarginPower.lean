import P21481.ShortSliceDoubling
open Filter Topology
namespace P21481

theorem margin_power (d : ℕ) (B D : ℝ) {c ν : ℝ}
    (hc : 0 < c) (hν : 0 < ν) :
    ∃ α > (0:ℝ), ∀ᶠ t : ℝ in atTop, 64*B*(D*t^(-ν)) ≤ (t^(-α))^(d+3)*c := by
  let α := (ν/2)/((d+3:ℕ):ℝ)
  refine ⟨α,by unfold α; positivity,?_⟩
  have htend : Tendsto (fun t : ℝ => (64*B*D)*t^(-(ν/2))) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop (half_pos hν)).const_mul (64*B*D)
  filter_upwards [eventually_gt_atTop 0,htend.eventually (eventually_le_nhds hc)] with t ht h
  have he : -α*((d+3:ℕ):ℝ) = -(ν/2) := by
    unfold α
    rw [neg_mul,div_mul_cancel₀ _ (by positivity)]
  rw [← Real.rpow_mul_natCast ht.le,he]
  calc
    _ = (64*B*D)*(t^(-(ν/2))*t^(-(ν/2))) := by
      rw [← Real.rpow_add ht,show -(ν/2)+ -(ν/2) = -ν by ring]
      ring
    _ = t^(-(ν/2))*((64*B*D)*t^(-(ν/2))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h (by positivity)

end P21481
