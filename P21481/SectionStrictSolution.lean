import P21481.SectionStrictSupport
import P21481.SectionCompactnessMass
import P21481.OneSided
import P21481.ExposedTest
import P21481.AffineTilt
open MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {D A : Set E} {u : E → ℝ} {x y p : E}

variable [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
    {a b : ℝ}

theorem section_strict_negative (ho : IsOpen D) (hd : Bornology.IsBounded D)
    (hu : ZeroBoundaryConvex D u) (ha : 0 < a) (hb : 0 < b)
    (hm : ∀ A ⊆ D, MeasurableSet A →
      ENNReal.ofReal a * μ A ≤ μ (slopeImage D u A) ∧
      μ (slopeImage D u A) ≤ ENNReal.ofReal b * μ A)
    (hn : ∀ z ∈ D, u z < 0) : StrictConvexOn ℝ D u := by
  apply section_strict_of_support ho hu.1
  intro w hw q hq z hz hne
  exact section_strict_support μ ho hd hu ha hb hm hw (hn w hw) hq hz hne

theorem section_strict_solution [Nontrivial E] (ho : IsOpen D) (hd : Bornology.IsBounded D)
    (hu : ZeroBoundaryConvex D u) (ha : 0 < a) (hb : 0 < b)
    {f : E → ℝ} (hf : ∀ y ∈ D, a ≤ f y ∧ f y ≤ b)
    (hm : ∀ A ⊆ D, MeasurableSet A →
      μ (slopeImage D u A) = ∫⁻ y in A, ENNReal.ofReal (f y) ∂μ) :
    StrictConvexOn ℝ D u := by
  apply section_strict_negative μ ho hd hu ha hb
  · intro B hs hB
    exact section_density_order μ hf hs hB (hm B hs hB)
  intro w hw
  obtain ⟨r,hr,hi⟩ := Metric.isOpen_iff.mp ho w hw
  obtain ⟨δ,hδ,hg⟩ := section_interior_gap μ ha (half_pos hr)
  have h := hg w D u f (by rw [show 2*(r/2) = r by ring]; exact hi) hu.1
    (zero_dirichlet_nonpos μ (alexandrov_zero_comparison_proved μ) ho hd hu)
    (fun y hy => (hf y hy).1) (hm _ ((ball_subset_ball (half_lt_self hr).le).trans hi) measurableSet_ball)
  linarith
end P21481
