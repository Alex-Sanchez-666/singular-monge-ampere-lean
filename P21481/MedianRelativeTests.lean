import P21481.MedianRelativeLimit
import P21481.MedianStrongTests
import P21481.MedianRootScale
open MeasureTheory Set Metric Filter Topology ProbabilityTheory
open scoped ENNReal Pointwise
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [μ.IsAddHaarMeasure]

def MedianWeakStar (μ : Measure E) (X : Set E) (p : E → ℝ) (m : E) (b : ℝ)
    {ι : Type*} (s : ι → ℝ) (l : Filter ι) : Prop :=
  ∀ f : E → ℝ, Integrable f μ → HasCompactSupport f →
    Tendsto (fun i => ∫ x, (p (m+s i • x) - X.indicator (fun _ => b) (m+s i • x)) * f x ∂μ)
      l (𝓝 0)

omit [Nontrivial E] in
theorem median_relative_tests {X : Set E} {p : E → ℝ} (ho : IsOpen X)
    (hp : AEMeasurable p μ) (hz : ∀ y ∉ X, p y = 0)
    (hb : ∀ M : ℝ, 0 < M → ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧
      ∀ᵐ y ∂μ, y ∈ X ∩ ball 0 M → c ≤ p y ∧ p y ≤ C)
    {m : E} {b : ℝ} (hv : RelativeLebesgueValue μ X p m b)
    {ι : Type*} {l : Filter ι} {s : ι → ℝ} (hs : Tendsto s l (𝓝[>] 0)) :
    MedianWeakStar μ X p m b s l := by
  obtain ⟨C,hC,h⟩ := median_error_bound ho hp hz hb m b hs
  intro f hf hk
  exact median_strong_tests (q:=fun i x => p (m+s i • x) - X.indicator (fun _ => b) (m+s i • x))
    hC h (fun _ hr => (median_relative_limit ho hz hv hr).comp hs) hf hk

omit [Nontrivial E] in
theorem median_relative_full_scale {X : Set E} {p : E → ℝ} (ho : IsOpen X)
    (hp : AEMeasurable p μ) (hz : ∀ y ∉ X, p y = 0)
    (hb : ∀ M : ℝ, 0 < M → ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧
      ∀ᵐ y ∂μ, y ∈ X ∩ ball 0 M → c ≤ p y ∧ p y ≤ C)
    {m : E} {b : ℝ} (hv : RelativeLebesgueValue μ X p m b) {d : ℕ} (hd : 0 < d) :
    MedianWeakStar μ X p m b (fun a : ℝ => a^((d:ℝ)⁻¹)) (𝓝[>] 0) :=
  median_relative_tests ho hp hz hb hv (median_root_scale tendsto_id hd)
end P21481
