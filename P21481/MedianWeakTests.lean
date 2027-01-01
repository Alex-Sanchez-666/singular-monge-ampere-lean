import P21481.MedianPairError
open MeasureTheory Set Metric Filter Topology
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    [ProperSpace E] {μ : Measure E} [μ.Regular]

theorem median_weak_tests {ι : Type*} {l : Filter ι} {p : ι → E → ℝ}
    {C b : ℝ} (hc : 0 < C) (hb : 0 < b)
    (h : ∀ K : Set E, IsCompact K → ∀ᶠ i in l, AEMeasurable (p i) μ ∧
      ∀ᵐ x ∂μ, x ∈ K → ‖p i x‖ ≤ C)
    (ht : ∀ g : E → ℝ, Continuous g → HasCompactSupport g →
      Tendsto (fun i => ∫ x, p i x * g x ∂μ) l (𝓝 (b * ∫ x, g x ∂μ)))
    {f : E → ℝ} (hf : Integrable f μ) (hk : HasCompactSupport f) :
    Tendsto (fun i => ∫ x, p i x * f x ∂μ) l (𝓝 (b * ∫ x, f x ∂μ)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let δ := ε/(2*(C+b))
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨g,hg,he,hg',hi⟩ := hf.exists_hasCompactSupport_integral_sub_le hd
  filter_upwards [h _ (hk.isCompact.union hg.isCompact),
    Metric.tendsto_nhds.mp (ht g hg' hg) _ (half_pos hε)] with i ha h1
  have h2 := (median_pair_error ha.1 hf hi ha.2).trans (mul_le_mul_of_nonneg_left he hc.le)
  have h3 := median_pair_error (p:=fun _ => b) (C:=b) aemeasurable_const hf hi
    (Eventually.of_forall (fun _ _ => by simp [Real.norm_of_nonneg hb.le]))
  rw [integral_const_mul,integral_const_mul] at h3
  have h4 := h3.trans (mul_le_mul_of_nonneg_left he hb.le)
  have hd' : (C+b)*δ = ε/2 := by unfold δ; field_simp
  refine (dist_triangle _ (∫ x, p i x*g x ∂μ) _).trans_lt ?_
  have ht' := dist_triangle (∫ x, p i x*g x ∂μ) (b * ∫ x, g x ∂μ) (b * ∫ x, f x ∂μ)
  rw [dist_comm (b * ∫ x, g x ∂μ)] at ht'
  simp only [dist_eq_norm] at ht' h1 ⊢
  linarith
end P21481
