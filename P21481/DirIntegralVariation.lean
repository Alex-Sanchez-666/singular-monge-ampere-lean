import P21481.DirVariation
open MeasureTheory Metric Set Filter Topology
open scoped RealInnerProductSpace ENNReal
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {K : Set E} {u f : E → ℝ}
variable [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

/-- A common finite-measure set outside which the perturbation has
no effect suffices for differentiating the integral on the whole space. -/
theorem dir_integral_variation (hk : IsCompact K) (hne : K.Nonempty)
    (hu : ContinuousOn u K) (hf : ContinuousOn f K)
    {t : ℕ → ℝ} (hp : ∀ n, 0 < t n) (ht : Tendsto t atTop (𝓝 0))
    {B : Set E} (hb : MeasurableSet B) (hm : μ B ≠ ∞)
    (hout : ∀ n, ∀ y ∉ B,
      openConjugate K (fun a => u a - t n * f a) y = openConjugate K u y) :
    Tendsto (fun n => ∫ y,
      (openConjugate K (fun a => u a - t n * f a) y - openConjugate K u y) / t n ∂μ)
      atTop (𝓝 (∫ y, f (gradient (openConjugate K u) y) ∂μ)) := by
  obtain ⟨M,hM⟩ := hk.exists_bound_of_continuousOn hf
  have hv (n : ℕ) : ContinuousOn (fun a => u a - t n * f a) K :=
    hu.sub (continuousOn_const.mul hf)
  apply tendsto_integral_of_dominated_convergence (B.indicator fun _ => M)
  · intro n
    exact (((dir_dual_continuous hk hne (hv n)).sub
      (dir_dual_continuous hk hne hu)).div_const _).aestronglyMeasurable
  · exact (integrableOn_const hm).integrable_indicator hb
  · intro n
    filter_upwards [compact_inverse_ae μ hk hne hu,
      compact_inverse_ae μ hk hne (hv n)] with y hy hz
    by_cases h : y ∈ B
    · rw [indicator_of_mem h,Real.norm_eq_abs,abs_le]
      have hs := dir_diff_bounds hk hu hf (hp n) hy.1 hy.2.1 hz.1 hz.2.1
      simp only [Real.norm_eq_abs,abs_le] at hM
      exact ⟨(hM _ hy.1).1.trans hs.1,hs.2.trans (hM _ hz.1).2⟩
    · simp [h,hout n y h]
  exact dir_variation_ae μ hk hne hu hf hp ht
end P21481
