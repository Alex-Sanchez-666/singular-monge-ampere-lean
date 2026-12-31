import P21481.WeightedVarianceBound
import P21481.ClipCenter
import P21481.PositionFatou
open TopologicalSpace Metric Set Filter Topology MeasureTheory
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E]

theorem varying_center_fatou {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {F : E → X → ℝ≥0∞} (hm : ∀ a, AEMeasurable (F a) μ)
    (hc : ∀ᵐ x ∂μ, Continuous fun a => F a x)
    {s : ℕ → Set X} (hs : ∀ n, MeasurableSet (s n))
    (hu : ∀ᵐ x ∂μ, ∀ᶠ n in atTop, x ∈ s n)
    {a : ℕ → E} {p : E} (ha : Tendsto a atTop (𝓝 p)) {A : ℝ≥0∞}
    (hl : ∀ n, (∫⁻ x in s n, F (a n) x ∂μ) ≤ A) :
    (∫⁻ x, F p x ∂μ) ≤ A := by
  let G := fun n => (s n).indicator (F (a n))
  have hg (n : ℕ) : AEMeasurable (G n) μ := (hm _).indicator (hs _)
  have ht : ∀ᵐ x ∂μ, Tendsto (fun n => G n x) atTop (𝓝 (F p x)) := by
    filter_upwards [hu,hc] with x hx hcx
    refine ((hcx.tendsto p).comp ha).congr' ?_
    filter_upwards [hx] with n hn
    exact (indicator_of_mem hn _).symm
  refine position_fatou μ hg ht (C := 0) (by simp) (e := fun _ => 0) tendsto_const_nhds ?_
  intro n
  simpa only [G,lintegral_indicator (hs n),zero_mul,add_zero] using hl n

end P21481
