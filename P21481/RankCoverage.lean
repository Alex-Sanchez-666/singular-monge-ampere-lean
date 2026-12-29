import P21481.Transport
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
open MeasureTheory
open Set Metric
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {X : Set E} {H : E → ℝ} {F : E → E}

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [μ.IsAddHaarMeasure]

theorem rank_coverage_off_subspace (K : Submodule ℝ E) (hk : K ≠ ⊤)
    (hcov : ∀ x ∈ ball (0:E) 1, x ∉ K → x ∈ F '' X) :
    ∀ᵐ x ∂rankLaw μ, x ∈ F '' X := by
  have h : ∀ᵐ x ∂μ, x ∉ K := by
    rw [ae_iff,show {x : E | ¬ x ∉ K} = (K : Set E) by ext; simp]
    exact Measure.addHaar_submodule μ K hk
  have hac : singularRadialMeasure μ ≪ μ := withDensity_absolutelyContinuous _ _
  filter_upwards [show ∀ᵐ x ∂rankLaw μ, x ∈ ball (0:E) 1 from ae_restrict_mem measurableSet_ball,
    ae_restrict_of_ae (hac.ae_le h)] with x hx hn
  exact hcov x hx hn

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] in
theorem supported_density_full {p : E → ℝ} (ho : IsOpen X) :
    ∀ᵐ y ∂μ.withDensity (fun y => ENNReal.ofReal (X.indicator p y)), y ∈ X := by
  have he : (fun y => ENNReal.ofReal (X.indicator p y)) =
      X.indicator (fun y => ENNReal.ofReal (p y)) := by
    funext y
    by_cases h : y ∈ X <;> simp [h]
  rw [he,withDensity_indicator ho.measurableSet]
  exact (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem ho.measurableSet)
end P21481
