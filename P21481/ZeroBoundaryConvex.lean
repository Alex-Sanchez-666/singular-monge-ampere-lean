import P21481.Restriction
open MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Convex on the open domain with a continuous zero boundary trace. -/
def ZeroBoundaryConvex (S : Set E) (v : E → ℝ) : Prop :=
  ConvexOn ℝ S v ∧ ContinuousOn v (closure S) ∧ ∀ x ∈ frontier S, v x = 0

theorem ZeroBoundaryConvex.mul {S : Set E} {v : E → ℝ}
    (hv : ZeroBoundaryConvex S v) {a : ℝ} (ha : 0 ≤ a) :
    ZeroBoundaryConvex S (fun x => a * v x) := by
  refine ⟨⟨hv.1.1,?_⟩,continuousOn_const.mul hv.2.1,fun x hx => by simp only [hv.2.2 x hx,mul_zero]⟩
  intro x hx y hy b c hb hc he
  have h := mul_le_mul_of_nonneg_left (hv.1.2 hx hy hb hc he) ha
  simp only [smul_eq_mul] at h ⊢
  linarith

variable [MeasurableSpace E]

/-- Zero boundary case of De Philippis–Figalli, Lemma 2.7. -/
def AlexandrovZeroComparison (μ : Measure E) : Prop :=
  ∀ S : Set E, IsOpen S → Bornology.IsBounded S → S.Nonempty → Convex ℝ S →
    ∀ u v : E → ℝ, ZeroBoundaryConvex S u → ZeroBoundaryConvex S v →
    (∀ A ⊆ S, MeasurableSet A → μ (slopeImage S u A) ≤ μ (slopeImage S v A)) →
    ∀ x ∈ S, v x ≤ u x

/-- De Philippis–Figalli, Theorem 2.9, for the locally finite Alexandrov
measure of a convex function on a neighborhood of the closed domain. -/
def AlexandrovDirichlet (μ : Measure E) : Prop :=
  ∀ S : Set E, IsOpen S → Bornology.IsBounded S → S.Nonempty → Convex ℝ S →
    ∀ D : Set E, IsOpen D → closure S ⊆ D → ∀ W : E → ℝ, ConvexOn ℝ D W →
      ∃ v : E → ℝ, ZeroBoundaryConvex S v ∧
        ∀ A ⊆ S, MeasurableSet A → μ (slopeImage S v A) = μ (slopeImage D W A)

end P21481
