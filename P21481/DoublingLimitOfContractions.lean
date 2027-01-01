import P21481.ShortSliceVolume
open MeasureTheory Set Metric Filter Topology
open scoped ENNReal Pointwise RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem doubling_limit_of_contractions (S : ℝ → ℝ) (n : ℕ)
    (h : ∀ b ∈ Ioo (0:ℝ) 1, ∀ᶠ t : ℝ in atTop,
      1 ≤ S (2*t) / S t ∧ S (2*t) / S t ≤ ((1-b)^n)⁻¹) :
    Tendsto (fun t : ℝ => S (2*t) / S t) atTop (𝓝 1) := by
  refine tendsto_order.2 ⟨fun a ha => ?_,fun a ha => ?_⟩
  · filter_upwards [h (1/2) (by constructor <;> norm_num)] with t ht
    exact ha.trans_le ht.1
  have ht : Tendsto (fun b : ℝ => ((1-b)^n)⁻¹) (𝓝[>] 0) (𝓝 1) := by
    have h0 : Tendsto (fun b : ℝ => 1-b) (𝓝[>] 0) (𝓝 1) := by
      have hid : Tendsto (fun b : ℝ => b) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_right nhdsWithin_le_nhds
      simpa using hid.const_sub 1
    simpa using (h0.pow n).inv₀ (by simp)
  obtain ⟨b,hb,hb'⟩ := ((show ∀ᶠ b : ℝ in 𝓝[>] 0, b ∈ Ioo (0:ℝ) 1 from Ioo_mem_nhdsGT zero_lt_one).and
    (ht.eventually (Iio_mem_nhds ha))).exists
  filter_upwards [h b hb] with t ht'
  exact ht'.2.trans_lt hb'

end P21481
