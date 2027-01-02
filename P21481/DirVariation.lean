import P21481.DirDualBounds
open MeasureTheory Metric Set Filter Topology
open scoped RealInnerProductSpace ENNReal
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {K : Set E} {u f : E → ℝ}
variable [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

/-- First variation under continuous perturbations, even when a maximizing
point is on the boundary of the compact set. -/
theorem dir_variation_ae (hk : IsCompact K) (hne : K.Nonempty)
    (hu : ContinuousOn u K) (hf : ContinuousOn f K)
    {t : ℕ → ℝ} (hp : ∀ n, 0 < t n) (ht : Tendsto t atTop (𝓝 0)) :
    ∀ᵐ y ∂μ, Tendsto (fun n =>
      (openConjugate K (fun a => u a - t n * f a) y - openConjugate K u y) / t n)
      atTop (𝓝 (f (gradient (openConjugate K u) y))) := by
  let v := fun (n : ℕ) (a : E) => u a - t n * f a
  have hv (n : ℕ) : ContinuousOn (v n) K := hu.sub (continuousOn_const.mul hf)
  obtain ⟨M,hM⟩ := hk.exists_bound_of_continuousOn hf
  have hl : TendstoUniformlyOn v u atTop K := by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    have h0 : Tendsto (fun n => t n * M) atTop (𝓝 0) := by
      simpa using ht.mul_const M
    filter_upwards [h0.eventually (gt_mem_nhds hε)] with n hn x hx
    simp only [v,dist_eq_norm,sub_sub_cancel,norm_mul,Real.norm_of_nonneg (hp n).le]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hM x hx) (hp n).le) hn
  filter_upwards [compact_inverse_ae μ hk hne hu,
    ae_all_iff.mpr (fun n => compact_inverse_ae μ hk hne (hv n)),
    compact_inverse_tendsto μ hk hne hv hu hl] with y hy hz he
  have hr := (hf _ hy.1).tendsto.comp (tendsto_nhdsWithin_iff.mpr
    ⟨he,Eventually.of_forall (fun n => (hz n).1)⟩)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hr
    (fun n => (dir_diff_bounds hk hu hf (hp n) hy.1 hy.2.1 (hz n).1 (hz n).2.1).1)
    (fun n => (dir_diff_bounds hk hu hf (hp n) hy.1 hy.2.1 (hz n).1 (hz n).2.1).2)
end P21481
