import P21481.AlignedTestSubsequence
import P21481.RotateInput
open MeasureTheory Metric Set Filter Topology
open scoped RealInnerProductSpace ENNReal
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Nontrivial E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [μ.IsAddHaarMeasure]


theorem higher_rank_test_limit (D : ℕ → E ≃ₗ[ℝ] E) (Q : E →L[ℝ] E)
    (hD : Tendsto (fun i => (D i).toContinuousLinearEquiv.toContinuousLinearMap) atTop (𝓝 Q))
    (hrank : 2 ≤ Module.finrank ℝ (LinearMap.range Q.toLinearMap))
    (f : E → ℝ≥0∞) (R : ℝ) (M : ℝ≥0∞) (hM : M ≠ ∞) (hf : Measurable f)
    (hc : ∀ᵐ x ∂singularRadialMeasure μ, ContinuousAt f (Q x))
    (hb : ∀ x, f x ≤ M) (hz : ∀ x, R < ‖x‖ → f x = 0) :
    Tendsto (fun i => ∫⁻ x, f x ∂(singularRadialMeasure μ).map (D i)) atTop
      (𝓝 (∫⁻ x, f x ∂(singularRadialMeasure μ).map Q)) := by
  apply tendsto_of_subseq_tendsto
  intro ψ hψ
  obtain ⟨φ,S,_,ht⟩ := aligned_test_subsequence μ (D ∘ ψ) Q (hD.comp hψ) hrank
  have hh := ht f R M hM hf hc hb hz
  simp_rw [radial_rotate_input] at hh
  exact ⟨φ,hh⟩
end P21481
