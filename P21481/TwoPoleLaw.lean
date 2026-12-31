import P21481.ProjectedEven
open MeasureTheory Metric Set Filter Topology
open scoped RealInnerProductSpace ENNReal
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Nontrivial E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [μ.IsAddHaarMeasure]


noncomputable def twoPoleLaw (e : E) : Measure E :=
  (2:ℝ≥0∞)⁻¹ • ((volume.restrict (Ioi (0:ℝ))).map (fun r => r • e) +
    (volume.restrict (Ioi (0:ℝ))).map (fun r => -(r • e)))

omit [Nontrivial E] [FiniteDimensional ℝ E] in
theorem two_pole_integral (e : E) {f : E → ℝ} (hf : Continuous f) (hn : ∀ x, 0 ≤ f x) :
    ∫⁻ x, ENNReal.ofReal (f x) ∂twoPoleLaw e =
      (2:ℝ≥0∞)⁻¹ * ∫⁻ r in Ioi (0:ℝ), ENNReal.ofReal (f (r • e) + f (-(r • e))) ∂volume := by
  have hp : Measurable (fun r : ℝ => r • e) := by fun_prop
  have hm : Measurable (fun r : ℝ => -(r • e)) := by fun_prop
  rw [twoPoleLaw,lintegral_smul_measure,smul_eq_mul,lintegral_add_measure,
    lintegral_map hf.measurable.ennreal_ofReal hp,lintegral_map hf.measurable.ennreal_ofReal hm]
  simp_rw [ENNReal.ofReal_add (hn _) (hn _)]
  rw [lintegral_add_left (show Measurable (fun r : ℝ => ENNReal.ofReal (f (r • e))) from
    (hf.measurable.comp hp).ennreal_ofReal)]
end P21481
