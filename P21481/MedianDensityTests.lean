import P21481.MedianLocalBound
import P21481.MedianWeakTests
open MeasureTheory Set Metric Filter Topology ProbabilityTheory
open scoped ENNReal Pointwise
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [μ.IsAddHaarMeasure]

omit [Nontrivial E] in
theorem median_density_tests {X : Set E} {m : E} (hm : X ∈ 𝓝 m)
    {p : E → ℝ} (hp : AEMeasurable p μ)
    (hb : ∀ M : ℝ, 0 < M → ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧
      ∀ᵐ y ∂μ, y ∈ X ∩ ball 0 M → c ≤ p y ∧ p y ≤ C)
    {ι : Type*} {l : Filter ι} {s : ι → ℝ} (hs : Tendsto s l (𝓝[>] 0))
    {b : ℝ} (hb' : 0 < b)
    (ht : ∀ g : E → ℝ, Continuous g → HasCompactSupport g →
      Tendsto (fun i => ∫ x, p (m+s i • x) * g x ∂μ) l (𝓝 (b * ∫ x, g x ∂μ)))
    {f : E → ℝ} (hf : Integrable f μ) (hk : HasCompactSupport f) :
    Tendsto (fun i => ∫ x, (p (m+s i • x) - X.indicator (fun _ => b) (m+s i • x)) * f x ∂μ)
      l (𝓝 0) := by
  obtain ⟨C,hC,h⟩ := median_local_bound hs hm hp hb
  have hl := median_weak_tests (p:=fun i x => p (m+s i • x)) hC hb' h ht hf hk
  have ht' := hl.sub_const (b * ∫ x, f x ∂μ)
  rw [sub_self] at ht'
  apply ht'.congr'
  filter_upwards [h _ hk.isCompact,
    median_local_shrink (tendsto_nhds_of_tendsto_nhdsWithin hs) hm hk.isCompact] with i hi h1
  have h2 := median_pair_integrable (p:=fun x => p (m+s i • x)) hi.1 hf hi.2
  rw [← integral_const_mul,← integral_sub h2 (hf.const_mul b)]
  apply integral_congr_ae
  refine Eventually.of_forall fun x => ?_
  by_cases hx : f x = 0
  · simp [hx]
  dsimp only
  rw [indicator_of_mem (h1 x (subset_closure hx)),sub_mul]
end P21481
