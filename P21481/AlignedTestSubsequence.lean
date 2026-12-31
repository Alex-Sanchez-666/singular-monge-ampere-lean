import P21481.AlignPrincipalInputs
import P21481.ProjectedCylinder
import P21481.ProjectedLIntegral
open MeasureTheory Metric Set Filter Topology
open scoped RealInnerProductSpace ENNReal
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Nontrivial E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [μ.IsAddHaarMeasure]


theorem aligned_test_subsequence (D : ℕ → E ≃ₗ[ℝ] E) (Q : E →L[ℝ] E)
    (hD : Tendsto (fun i => (D i).toContinuousLinearEquiv.toContinuousLinearMap) atTop (𝓝 Q))
    (hrank : 2 ≤ Module.finrank ℝ (LinearMap.range Q.toLinearMap)) :
    ∃ (φ : ℕ → ℕ) (S : ℕ → E ≃ₗᵢ[ℝ] E), StrictMono φ ∧
      ∀ (f : E → ℝ≥0∞) (R : ℝ) (M : ℝ≥0∞), M ≠ ∞ → Measurable f →
      (∀ᵐ x ∂singularRadialMeasure μ, ContinuousAt f (Q x)) →
      (∀ x, f x ≤ M) → (∀ x, R < ‖x‖ → f x = 0) →
      Tendsto (fun i => ∫⁻ x, f x ∂(singularRadialMeasure μ).map
        ((S i).toLinearEquiv.trans (D (φ i)))) atTop
        (𝓝 (∫⁻ x, f x ∂(singularRadialMeasure μ).map Q)) := by
  obtain ⟨φ,S,hφ,ht,hdom⟩ := align_principal_inputs D Q hD
  refine ⟨φ,S,hφ,?_⟩
  intro f R M hM hf hc hb hz
  exact projected_lintegral_limit (singularRadialMeasure μ) _ Q ht
    (by norm_num : (0:ℝ) ≤ 2) hM hdom (projected_cylinder_finite μ Q hrank (2*R)) hf hc hb hz
end P21481
