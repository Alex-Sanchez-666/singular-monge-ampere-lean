import P21481.MedianLocalRankTest
import P21481.MedianTestVolume
import P21481.MedianDilatedTest
import P21481.MedianPullback
open MeasureTheory Set Metric Filter Topology ProbabilityTheory
open scoped ENNReal Pointwise
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [μ.IsAddHaarMeasure]

theorem median_vague_limit {d : ℕ} (hd : Module.finrank ℝ E = d)
    {u : E → ℝ} {P : Measure E} (hlaw : (rankLaw μ).map (gradient u) = P)
    (hq : ∀ x ∈ ball (0:E) 1, slopes (ball 0 1) u x = {gradient u x})
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {a : ι → ℝ}
    (ha : Tendsto a l (𝓝[>] 0)) {R : ℝ} (hr : 0 < R)
    (hl : TendstoLocallyUniformly (fun i => medianZoom d u (a i)) (medianProfile d R) l)
    (g : E → ℝ) (hg : Continuous g) (hk : HasCompactSupport g) :
    Tendsto (fun i => (∫ y, g (((a i)^((d:ℝ)⁻¹))⁻¹ • (y-gradient u 0)) ∂P)/a i) l
      (𝓝 ((R^d*μ.real (ball 0 1))⁻¹ * ∫ y, g y ∂μ)) := by
  have hp : 0 < d := by rw [← hd]; exact Module.finrank_pos
  obtain ⟨M,hM,hb⟩ := hk.isCompact.isBounded.exists_pos_norm_le
  obtain ⟨C,hC⟩ := hk.isCompact.exists_bound_of_continuousOn hg.continuousOn
  have hgc (x : E) : ‖g x‖ ≤ max 0 C := by
    by_cases h : g x = 0
    · rw [h,norm_zero]; exact le_max_left _ _
    exact (hC x (subset_closure (show x ∈ Function.support g from h))).trans (le_max_right _ _)
  let s := (M+1)/R
  have hs : 0 < s := by unfold s; positivity
  have hm : M < R*s := by unfold s; rw [mul_div_cancel₀ _ hr.ne']; linarith
  have hz (x : E) (h : M < ‖x‖) : g x = 0 := by
    by_contra hn
    exact h.not_ge (hb x (subset_closure (show x ∈ Function.support g from hn)))
  rw [← median_test_volume μ hd hr hs g (fun x hx => hz x (hm.trans_le hx))]
  have ht := (median_dilated_test μ hd hr hs hl g hg hgc).const_mul (s^d)
  apply ht.congr'
  have h0 : Tendsto (fun i => a i*s^d) l (𝓝 0) := by
    simpa using (tendsto_nhds_of_tendsto_nhdsWithin ha).mul_const (s^d)
  filter_upwards [ha.eventually self_mem_nhdsWithin,h0.eventually (gt_mem_nhds zero_lt_one),
    median_pullback hp hq ha hs hm hl] with i hi h1 h2
  have hi' : 0 < a i := hi
  let f := fun y => g (((a i)^((d:ℝ)⁻¹))⁻¹ • (y-gradient u 0))
  have hf : Measurable f := hg.measurable.comp ((measurable_id.sub measurable_const).const_smul _)
  have he := median_local_rank_test μ (mul_pos hi' (pow_pos hs d)) h1
    (f:=f ∘ gradient u) (hf.comp (gradient_measurable _)) (by
      intro x hx h
      exact hz _ (lt_of_not_ge fun he => h.not_ge (h2 x hx he)))
  rw [← hlaw,integral_map (gradient_measurable u).aemeasurable hf.aestronglyMeasurable]
  change _ = (∫ x, (f ∘ gradient u) x ∂rankLaw μ)/a i
  rw [he,mul_assoc,mul_div_cancel_left₀ _ hi'.ne']
  simp only [medianZoom,smul_smul,Function.comp_apply,f]
end P21481
