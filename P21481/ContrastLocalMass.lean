import P21481.MedianScaledTransport
import P21481.MedianLocalBound
open MeasureTheory Set Metric Filter Topology ProbabilityTheory
open scoped ENNReal Pointwise
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [μ.IsAddHaarMeasure]


omit [Nontrivial E] in
theorem contrast_local_mass {X : Set E} (hx : Convex ℝ X)
    {p : E → ℝ} (hp : AEMeasurable p μ) {m : E} {V : Set E} (hv : V ∈ 𝓝 m)
    {b δ : ℝ} (hb : 0 < b) (hd : δ ≤ 1/2)
    (h : ∀ᵐ y ∂μ, y ∈ X ∩ V → 1-δ ≤ p y / b ∧ p y / b ≤ 1+δ)
    {K : Set E} (hk : IsCompact K) :
    ∀ᶠ s : ℝ in 𝓝[>] 0, ∀ B ⊆ K, MeasurableSet B → (∀ x ∈ B, m+s • x ∈ closure X) →
      (1-δ)*b * μ.real B ≤ (∫ x in B, p (m+s • x) ∂μ) ∧
      (∫ x in B, p (m+s • x) ∂μ) ≤ (1+δ)*b * μ.real B := by
  have hn : ∀ᵐ y ∂μ, y ∉ frontier X := by
    simpa only [ae_iff, not_not, ofPred_mem_eq] using hx.addHaar_frontier μ
  filter_upwards [self_mem_nhdsWithin,median_local_shrink
    (show Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) from nhdsWithin_le_nhds) hv hk] with s hs hK
  intro B hB hm hcl
  let f := fun x => p (m+s • x)
  have hq := (quasiMeasurePreserving_add_left μ m).comp
    (μ.quasiMeasurePreserving_smul (show 0 < s from hs).ne')
  have hfin : μ B < ⊤ := (measure_mono hB).trans_lt hk.measure_lt_top
  have ha : ∀ᵐ x ∂μ.restrict B, (1-δ)*b ≤ f x ∧ f x ≤ (1+δ)*b := by
    filter_upwards [ae_restrict_mem hm,ae_restrict_of_ae (hq.ae hn),
      ae_restrict_of_ae (hq.ae h)] with x h1 h2 h3
    have hi : m+s • x ∈ X := by
      by_contra he
      exact h2 ⟨hcl x h1,fun h' => he (interior_subset h')⟩
    obtain ⟨hl,hu⟩ := h3 ⟨hi,hK x (hB h1)⟩
    exact ⟨(le_div_iff₀ hb).mp hl,(div_le_iff₀ hb).mp hu⟩
  have hi : IntegrableOn f B μ := by
    apply IntegrableOn.of_bound hfin (hp.comp_quasiMeasurePreserving hq).aestronglyMeasurable.restrict ((1+δ)*b)
    filter_upwards [ha] with x h'
    change ‖f x‖ ≤ (1+δ)*b
    rw [Real.norm_of_nonneg ((mul_nonneg (by linarith : 0 ≤ 1-δ) hb.le).trans h'.1)]
    exact h'.2
  have hc (t : ℝ) : t * μ.real B = ∫ _ in B, t ∂μ := by
    rw [setIntegral_const,smul_eq_mul,mul_comm]
  rw [hc,hc ((1+δ)*b)]
  exact ⟨integral_mono_ae (integrableOn_const hfin.ne) hi (ha.mono fun _ h' => h'.1),
    integral_mono_ae hi (integrableOn_const hfin.ne) (ha.mono fun _ h' => h'.2)⟩
end P21481
