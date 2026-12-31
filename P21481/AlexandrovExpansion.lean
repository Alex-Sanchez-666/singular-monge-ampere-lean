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

/-- Phase-one input, Alexandrov's almost everywhere quadratic approximation
for finite convex functions on open sets. No slope or inverse data. -/
def AlexandrovExpansion [MeasurableSpace E] (μ : Measure E) : Prop :=
  ∀ (D : Set E) (f : E → ℝ), IsOpen D → ConvexOn ℝ D f →
    ∀ᵐ x ∂μ, x ∈ D → ∃ p A, SecondExpansion f x p A

theorem SecondExpansion.slope_eq {D : Set E} {f : E → ℝ} {x p q : E}
    {A : E →L[ℝ] E} (h : SecondExpansion f x p A) (ho : IsOpen D)
    (hx : x ∈ D) (hq : q ∈ P21481.slopes D f x) : q = p := by
  have hh := (h.slopes ho hx 1 one_pos).self_of_nhds q (by simpa using hq)
  simpa [sub_eq_zero] using hh

theorem second_inverse [FiniteDimensional ℝ E] {D : Set E} {f : E → ℝ} {x p : E}
    {A B : E →L[ℝ] E} (ho : IsOpen D) (hc : ConvexOn ℝ D f)
    (hx : x ∈ D) (hf : FiniteConjugate D f)
    (ha : SecondExpansion f x p A)
    (hb : SecondExpansion (openConjugate D f) p x B) :
    (∀ v, B (A v) = v) ∧ (∀ v, A (B v) = v) := by
  have hi := inverse_slope_expansions ho hc hx hf (ha.slopes ho hx)
    (hb.slopes isOpen_univ (mem_univ p))
  have hinj : Function.Injective A.toLinearMap := Function.LeftInverse.injective
    (show Function.LeftInverse B A.toLinearMap from hi)
  refine ⟨hi,fun v => ?_⟩
  obtain ⟨u,hu⟩ := LinearMap.injective_iff_surjective.mp hinj v
  change A u = v at hu
  rw [← hu,hi]

end P21481
