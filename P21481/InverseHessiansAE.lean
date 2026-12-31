import P21481.AlexandrovExpansion
import P21481.SecondExpansionNonneg
import P21481.PositiveSymmetricInverse
import P21481.SecondExpansionSlopes
import P21481.InverseSlopeExpansions
import P21481.HomogeneousPairAE
import P21481.PolarUnit
open Set Metric Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

open MeasureTheory
open scoped ENNReal

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

/-- Both Alexandrov Hessians are positive definite and mutually inverse
at almost every transported pair. Only quadratic approximation is imported. -/
theorem inverse_hessians_ae (μ : Measure E) [μ.IsAddHaarMeasure]
    (alex : AlexandrovExpansion μ) {D : Set E} {G : E → ℝ} {w : E → ℝ≥0∞} {c : ℝ≥0∞}
    (ho : IsOpen D) (hc : ConvexOn ℝ D G) (hw : ∀ z ∉ D, w z = 0)
    (hm : (μ.withDensity w).map (gradient G) = c • singularRadialMeasure μ)
    (hf : FiniteConjugate D G) (hne : D.Nonempty) :
    ∀ᵐ y ∂μ.withDensity w, ∃ A B : E →L[ℝ] E,
      SecondExpansion G y (gradient G y) A ∧
      SecondExpansion (openConjugate D G) (gradient G y) y B ∧
      (∀ v, B (A v) = v) ∧ (∀ v, A (B v) = v) ∧
      (∀ v ≠ 0, 0 < ⟪A v,v⟫) ∧ (∀ v ≠ 0, 0 < ⟪B v,v⟫) := by
  have hF := open_conjugate_convex hf hne
  have ha : (μ.withDensity w).map (gradient G) ≪ μ := by
    rw [hm]
    exact (show c • singularRadialMeasure μ ≪ singularRadialMeasure μ from
      fun s hs => by rw [Measure.smul_apply,hs,smul_zero]).trans
        (withDensity_absolutelyContinuous _ _)
  filter_upwards [transport_pair_regular μ ho hc hw hm hF,
    (withDensity_absolutelyContinuous μ w).ae_le (alex D G ho hc),
    ae_of_ae_map (gradient_measurable G).aemeasurable
      (ha.ae_le (alex _ _ isOpen_univ hF))] with y hy h₁ h₂
  have hp := gradient_slope ho hc hy.1 hy.2.2.1
  have hq := (open_conjugate_pair hf hy.1 hp).2
  obtain ⟨p,A,hA⟩ := h₁ hy.1
  obtain ⟨q,B,hB⟩ := h₂ (mem_univ _)
  rw [← hA.slope_eq ho hy.1 hp] at hA
  rw [← hB.slope_eq isOpen_univ (mem_univ _) hq] at hB
  obtain ⟨hba,hab⟩ := second_inverse ho hc hy.1 hf hA hB
  exact ⟨A,B,hA,hB,hba,hab,
    positive_of_symmetric_inverse hA.1 (hA.nonneg ho hy.1 hp) hab,
    positive_of_symmetric_inverse hB.1 (hB.nonneg isOpen_univ (mem_univ _) hq) hba⟩

end P21481
