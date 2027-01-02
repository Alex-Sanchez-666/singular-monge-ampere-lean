import P21481.SectionDensityOrder
import P21481.DirichletReplacementBound
import P21481.ZeroComparisonProof
open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {D A : Set E} {u f : E → ℝ} {x z p : E} {h r s R a b : ℝ}

variable [Nontrivial E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]


theorem section_relative_error {v : E → ℝ} {c ε B : ℝ}
    (ho : IsOpen D) (hb : Bornology.IsBounded D) (hn : D.Nonempty)
    (hu : ZeroBoundaryConvex D u) (hv : ZeroBoundaryConvex D v)
    (he : 0 ≤ ε) (hs : ε ≤ 1/2) (hB : 0 ≤ B) (hlo : ∀ y ∈ D, -B ≤ u y)
    (hf : ∀ y ∈ D, |f y - c| ≤ ε*c)
    (hm : ∀ A ⊆ D, MeasurableSet A →
      μ (slopeImage D u A) = ∫⁻ y in A, ENNReal.ofReal (f y) ∂μ)
    (hc : ∀ A ⊆ D, MeasurableSet A →
      μ (slopeImage D v A) = ENNReal.ofReal c * μ A) :
    ∀ y ∈ D, |u y - v y| ≤ 2*ε*B := by
  refine dirichlet_replacement_bound μ (alexandrov_zero_comparison_proved μ)
    ho hb hn hu hv he hs hB hlo ?_
  intro A hA ha
  have hbounds (y : E) (hy : y ∈ D) : (1-ε)*c ≤ f y ∧ f y ≤ (1+ε)*c := by
    obtain ⟨h1,h2⟩ := abs_le.mp (hf y hy)
    constructor <;> linarith
  have h := section_density_order μ hbounds hA ha (hm A hA ha)
  rw [hc A hA ha,← mul_assoc,← mul_assoc,← ENNReal.ofReal_mul (by linarith : 0 ≤ 1-ε),
    ← ENNReal.ofReal_mul (by linarith : 0 ≤ 1+ε)]
  exact h
end P21481
