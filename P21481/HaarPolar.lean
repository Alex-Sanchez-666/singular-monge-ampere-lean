import P21481.Radial
open Set Metric MeasureTheory
open scoped ENNReal
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [μ.IsAddHaarMeasure]

theorem haar_polar_integral (f : E → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ x, f x ∂μ = ∫⁻ θ, ∫⁻ r : Ioi (0:ℝ), f ((r:ℝ) • (θ:E))
      ∂Measure.volumeIoiPow (Module.finrank ℝ E - 1) ∂μ.toSphere := by
  let g := fun p : sphere (0:E) 1 × Ioi (0:ℝ) => f ((p.2:ℝ) • (p.1:E))
  have hg : Measurable g := hf.comp (by fun_prop)
  have h := μ.measurePreserving_homeomorphUnitSphereProd.lintegral_comp_emb
    (Homeomorph.measurableEmbedding _) (f ∘ Subtype.val ∘ (homeomorphUnitSphereProd E).symm)
  simp only [Function.comp_apply,Homeomorph.symm_apply_apply] at h
  rw [lintegral_subtype_comap (measurableSet_singleton _).compl f,restrict_compl_singleton] at h
  exact h.trans (lintegral_prod g hg.aemeasurable)
end P21481
