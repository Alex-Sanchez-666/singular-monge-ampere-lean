import P21481.MassFromOpenBalls
import P21481.BallAlexandrovStability
open MeasureTheory Set Metric Filter Topology
open scoped ENNReal Pointwise RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
open TopologicalSpace

variable [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] in
theorem mass_on_expanding_domains {μ ν : Measure E}
    (hw : BallAlexandrovStability μ)
    {F : ℕ → E → ℝ} {u : E → ℝ} {D : ℕ → Set E}
    (hc : ∀ i, ConvexOn ℝ (D i) (F i)) (hu : ConvexOn ℝ univ u)
    (ht : TendstoLocallyUniformly F u atTop)
    (hm : ∀ i A, MeasurableSet A → A ⊆ interior (D i) →
      ν A = μ (slopeImage (D i) (F i) A))
    (hd : ∀ R : ℝ, ∀ᶠ i in atTop, ball (0:E) R ⊆ D i) :
    ∀ A, MeasurableSet A → ν A = μ (slopeImage univ u A) :=
  mass_from_open_balls hu (fun R hr => stable_mass_on_ball hw hc hu ht hm hr (hd R))

end P21481
