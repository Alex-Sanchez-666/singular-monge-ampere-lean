import P21481.Median

open MeasureTheory Metric Set
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [μ.IsAddHaarMeasure] {Q : E → E} {u : E → ℝ}

/-- Local density version of the singleton assertion in Theorem unique.
The transport law is given by a measurable selection of the subgradient. -/
theorem median_of_density [Nontrivial E] (hc : ConvexOn ℝ (ball (0:E) 1) u)
    (hQ : Measurable Q) (hsel : ∀ᵐ x ∂rankLaw μ, Q x ∈ slopes (ball 0 1) u x)
    {p : E → ℝ} (hlaw : (rankLaw μ).map Q = μ.withDensity (fun x => ENNReal.ofReal (p x)))
    {O : Set E} (hO : IsOpen O) (hK : slopes (ball 0 1) u 0 ⊆ O)
    {c C : ℝ} (hc0 : 0 < c) (hcC : c ≤ C)
    (hb : ∀ᵐ y ∂μ, y ∈ O → c ≤ p y ∧ p y ≤ C) :
    ∃ m, slopes (ball 0 1) u 0 = {m} := by
  have hac : (rankLaw μ).map Q ≪ μ := by
    rw [hlaw]
    exact withDensity_absolutelyContinuous _ _
  apply median_singleton hc hQ hac hsel
  refine ⟨O,c,C,hO,hK,hc0,hcC,?_⟩
  intro A hA hsub
  rw [hlaw, withDensity_apply _ hA, ← setLIntegral_const, ← setLIntegral_const]
  constructor
  · apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem hA, ae_restrict_of_ae hb] with y hy hp
    exact ENNReal.ofReal_le_ofReal (hp (hsub hy)).1
  · apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem hA, ae_restrict_of_ae hb] with y hy hp
    exact ENNReal.ofReal_le_ofReal (hp (hsub hy)).2
end P21481
