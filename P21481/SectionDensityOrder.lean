import P21481.SectionCompactness
import P21481.SectionLimitCompact
import P21481.DirMaximizer
import P21481.LocalAlexandrovLimit
open MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {D K A U : Set E} {u : E → ℝ}

variable (μ : Measure E)
omit [FiniteDimensional ℝ E] [BorelSpace E] in
theorem section_density_order {a b : ℝ} {f : E → ℝ}
    (hf : ∀ x ∈ D, a ≤ f x ∧ f x ≤ b) (hs : A ⊆ D) (ha : MeasurableSet A)
    (hm : μ (slopeImage D u A) = ∫⁻ y in A, ENNReal.ofReal (f y) ∂μ) :
    (Real.toNNReal a • μ) A ≤ μ (slopeImage D u A) ∧
    μ (slopeImage D u A) ≤ (Real.toNNReal b • μ) A := by
  rw [hm,Measure.smul_apply,Measure.smul_apply,ENNReal.smul_def,ENNReal.smul_def,
    smul_eq_mul,smul_eq_mul]
  change ENNReal.ofReal a * μ A ≤ _ ∧ _ ≤ ENNReal.ofReal b * μ A
  rw [← setLIntegral_const,← setLIntegral_const]
  exact ⟨setLIntegral_mono' ha (fun x hx => ENNReal.ofReal_le_ofReal (hf x (hs hx)).1),
    setLIntegral_mono' ha (fun x hx => ENNReal.ofReal_le_ofReal (hf x (hs hx)).2)⟩
end P21481
