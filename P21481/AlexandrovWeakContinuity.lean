import P21481.CylinderScaleMass
import P21481.CylinderTestLimit
import P21481.ProjectedOpenMass
import P21481.CylinderRestriction
import P21481.OpenConjugate
open MeasureTheory Set Metric Filter Topology
open scoped ENNReal Pointwise RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

variable [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

/-- Phase 1 literature input. Weak continuity of Alexandrov measures on the
whole space, as cited in contact.tex (Figalli, The Monge–Ampère Equation
and Its Applications, 2017, DOI 10.4171/170). -/
def AlexandrovWeakContinuity : Prop :=
  ∀ (f : ℕ → E → ℝ) (H : E → ℝ) (σ : ℕ → Measure E),
    (∀ i, ConvexOn ℝ univ (f i)) → ConvexOn ℝ univ H →
    TendstoLocallyUniformly f H atTop →
    (∀ i A, MeasurableSet A → σ i A = μ (slopeImage univ (f i) A)) →
    ∃ ρ : Measure E, IsLocallyFiniteMeasure ρ ∧ CompactTestLimit σ ρ ∧
      ∀ A, MeasurableSet A → ρ A = μ (slopeImage univ H A)

omit [μ.IsAddHaarMeasure] in
theorem identify_alexandrov_limit
    (hw : AlexandrovWeakContinuity μ)
    (f : ℕ → E → ℝ) (H : E → ℝ) (σ : ℕ → Measure E)
    (hc : ∀ i, ConvexOn ℝ univ (f i)) (hH : ConvexOn ℝ univ H)
    (ht : TendstoLocallyUniformly f H atTop)
    (hm : ∀ i A, MeasurableSet A → σ i A = μ (slopeImage univ (f i) A))
    (ν : Measure E) [IsLocallyFiniteMeasure ν] (hν : CompactTestLimit σ ν) :
    ∀ A, MeasurableSet A → ν A = μ (slopeImage univ H A) := by
  obtain ⟨ρ,hρ,hs,he⟩ := hw f H σ hc hH ht hm
  have heq := le_antisymm (hν.le hs (fun _ => le_rfl)) (hs.le hν (fun _ => le_rfl))
  rwa [heq]

end P21481
