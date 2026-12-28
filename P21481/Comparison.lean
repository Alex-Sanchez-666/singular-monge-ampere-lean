import P21481.Normalize
import P21481.Radial
open MeasureTheory Metric Filter Topology
open scoped ENNReal
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Full Alexandrov comparison on all Borel subsets of an origin ball.
Outer volume avoids imposing Borel measurability on the slope image. -/
def ComparableMA (μ : Measure E) (D : Set E) (u : E → ℝ) : Prop :=
  ∃ c C R : ℝ, 0 < c ∧ c ≤ C ∧ 0 < R ∧ ball 0 R ⊆ D ∧
    ∀ s ⊆ ball (0:E) R, MeasurableSet s →
      ENNReal.ofReal c * singularRadialMeasure μ s ≤ μ (slopeImage D u s) ∧
      μ (slopeImage D u s) ≤ ENNReal.ofReal C * singularRadialMeasure μ s

variable {μ : Measure E} [μ.IsAddHaarMeasure] {D : Set E} {u : E → ℝ}

omit [FiniteDimensional ℝ E] in
theorem comparable_normalized (h : ComparableMA μ D u) (m : E) :
    ComparableMA μ D (normalized u m) := by
  obtain ⟨c,C,R,hc,hC,hR,hD,h⟩ := h
  refine ⟨c,C,R,hc,hC,hR,hD,?_⟩
  intro s hs hm
  rw [mass_normalized]
  exact h s hs hm

theorem region_mass [Nontrivial E] (h : ComparableMA μ D u) :
    ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧ ∀ᶠ r in 𝓝[>] (0:ℝ),
      c * r ≤ μ.real (slopeRegion (slopes D u) r) ∧
      μ.real (slopeRegion (slopes D u) r) ≤ C * r := by
  obtain ⟨c,C,R,hc,hC,hR,_,h⟩ := h
  refine ⟨c,C,hc,hC,?_⟩
  filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
    (gt_mem_nhds hR)] with r hr hrR
  have hp : 0 < r := hr
  obtain ⟨lo,hi⟩ := h (closedBall 0 r) (closedBall_subset_ball hrR) measurableSet_closedBall
  rw [slopeImage_closedBall, singularRadialMeasure_closedBall μ hp] at lo hi
  have hf : ENNReal.ofReal C * ENNReal.ofReal r ≠ ⊤ := by finiteness
  have hlo := ENNReal.toReal_mono (ne_top_of_le_ne_top hf hi) lo
  have hhi := ENNReal.toReal_mono hf hi
  simpa only [measureReal_def, ENNReal.toReal_mul, ENNReal.toReal_ofReal hc.le,
    ENNReal.toReal_ofReal (hc.le.trans hC), ENNReal.toReal_ofReal hp.le] using And.intro hlo hhi
end P21481
