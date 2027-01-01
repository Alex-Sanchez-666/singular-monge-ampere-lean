import P21481.MedianMovingTest
open MeasureTheory Set Metric Filter Topology ProbabilityTheory
open scoped ENNReal Pointwise
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [μ.IsAddHaarMeasure]


omit [Nontrivial E] in
theorem median_moving_density {X : Set E} {p : E → ℝ} (ho : IsOpen X) (hx : Convex ℝ X)
    (hp : AEMeasurable p μ) (hz : ∀ y ∉ X, p y = 0)
    (hb : ∀ M : ℝ, 0 < M → ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧
      ∀ᵐ y ∂μ, y ∈ X ∩ ball 0 M → c ≤ p y ∧ p y ≤ C)
    {m : E} {b : ℝ} {ι : Type*} {l : Filter ι} {s : ι → ℝ}
    (hs : Tendsto s l (𝓝[>] 0)) (hw : MedianWeakStar μ X p m b s l)
    {K A : Set E} (hk : IsCompact K) (ha : IsCompact A)
    {B : ι → Set E} (hm : ∀ᶠ i in l, MeasurableSet (B i) ∧ B i ⊆ K ∧
      ∀ x ∈ B i, m+s i • x ∈ closure X)
    (hu : ∀ O : Set E, IsOpen O → A ⊆ O → ∀ᶠ i in l, B i ⊆ O)
    (hv : Tendsto (fun i => μ.real (B i)) l (𝓝 (μ.real A))) :
    Tendsto (fun i => ∫ x in B i, p (m+s i • x) ∂μ) l (𝓝 (b * μ.real A)) := by
  let q := fun i x => p (m+s i • x) - X.indicator (fun _ => b) (m+s i • x)
  obtain ⟨C,hC,h⟩ := median_error_bound ho hp hz hb m b hs
  have ht : Tendsto (fun i => ∫ x in B i, q i x ∂μ) l (𝓝 0) := by
    refine median_moving_test hC hk ha (h K hk) ?_ (hm.mono fun _ hi => ⟨hi.1,hi.2.1⟩) hu hv
    intro O hO hsub
    let f := O.indicator (fun _ => (1:ℝ))
    have hi : Integrable f μ := (integrable_indicator_iff hO).mpr
      (integrableOn_const (measure_ne_top_of_subset hsub hk.measure_lt_top.ne))
    have hf : HasCompactSupport f := hk.of_isClosed_subset (isClosed_tsupport _)
      (closure_minimal (support_indicator_subset.trans hsub) hk.isClosed)
    apply (hw f hi hf).congr'
    filter_upwards with i
    rw [← integral_indicator hO]
    apply integral_congr_ae
    filter_upwards with x
    by_cases he : x ∈ O <;> simp [f,he]
  have ht' := ht.add (hv.const_mul b)
  rw [zero_add] at ht'
  have hn : ∀ᵐ y ∂μ, y ∉ frontier X := by
    simpa only [ae_iff, not_not, ofPred_mem_eq] using hx.addHaar_frontier μ
  apply ht'.congr'
  filter_upwards [hm,h K hk,hs.eventually self_mem_nhdsWithin] with i hi hi' hsi
  have hfin : μ (B i) < ⊤ := (measure_mono hi.2.1).trans_lt hk.measure_lt_top
  have hq : IntegrableOn (q i) (B i) μ := by
    apply IntegrableOn.of_bound hfin hi'.1.aestronglyMeasurable.restrict C
    filter_upwards [ae_restrict_mem hi.1,ae_restrict_of_ae hi'.2] with x hx' h'
    exact h' (hi.2.1 hx')
  have he : (∫ _ in B i, b ∂μ) = b * μ.real (B i) := by
    rw [setIntegral_const,smul_eq_mul,mul_comm]
  rw [← he,← integral_add hq (integrableOn_const hfin.ne)]
  apply integral_congr_ae
  have htq := (quasiMeasurePreserving_add_left μ m).comp
    (μ.quasiMeasurePreserving_smul (show 0 < s i from hsi).ne')
  filter_upwards [ae_restrict_mem hi.1,ae_restrict_of_ae (htq.ae hn)] with x hx' h'
  have hy : m+s i • x ∈ X := by
    by_contra hh
    exact h' ⟨hi.2.2 x hx',fun h'' => hh (interior_subset h'')⟩
  simp [q,hy]
end P21481
