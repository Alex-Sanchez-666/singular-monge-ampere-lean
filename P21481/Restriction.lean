import Mathlib.Analysis.Convex.Extrema
import P21481.Comparison

/-! Restriction of a convex potential preserves all slopes at interior points. -/
namespace P21481
open MeasureTheory Metric Set
open scoped RealInnerProductSpace ENNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A supporting slope on a neighborhood supports the entire convex function. -/
theorem slopes_restrict {D s : Set E} {u : E → ℝ} {x : E}
    (hc : ConvexOn ℝ D u) (hs : s ⊆ D) (hx : x ∈ interior s) :
    slopes s u x = slopes D u x := by
  ext y
  constructor
  · intro hy
    have hlocal : IsLocalMin (normalized u y) x := by
      filter_upwards [mem_interior_iff_mem_nhds.mp hx] with z hz
      have h := hy z hz
      simp only [normalized, inner_sub_right] at *
      linarith
    have hmin := IsMinOn.of_isLocalMinOn_of_convexOn
      (hs (interior_subset hx)) (hlocal.isLocalMinOn D) (normalized_convex hc y)
    intro z hz
    have h := hmin hz
    change normalized u y x ≤ normalized u y z at h
    simp only [normalized, inner_sub_right] at *
    linarith
  · intro hy z hz
    exact hy z (hs hz)

/-- The entire slope image is unchanged on any set inside the restricted domain. -/
theorem slopeImage_restrict {D s A : Set E} {u : E → ℝ}
    (hc : ConvexOn ℝ D u) (hs : s ⊆ D) (hA : A ⊆ interior s) :
    slopeImage s u A = slopeImage D u A := by
  ext y
  simp only [slopeImage, mem_ofPred_eq]
  constructor <;> rintro ⟨x, hx, hy⟩ <;> refine ⟨x, hx, ?_⟩
  · rwa [← slopes_restrict hc hs (hA hx)]
  · rwa [slopes_restrict hc hs (hA hx)]

theorem slopeImage_closedBall_restrict {D A : Set E} {u : E → ℝ} {R : ℝ}
    (hc : ConvexOn ℝ D u) (hD : closedBall (0 : E) R ⊆ D)
    (hA : A ⊆ ball (0 : E) R) :
    slopeImage (closedBall (0 : E) R) u A = slopeImage D u A :=
  slopeImage_restrict hc hD (hA.trans ball_subset_interior_closedBall)

variable [MeasurableSpace E]

/-- Pointwise lower and upper measure comparisons transfer at every interior scale. -/
theorem measure_bounds_closedBall_restrict (μ ν : Measure E)
    {D : Set E} {u : E → ℝ} {R : ℝ} {c C : ℝ≥0∞}
    (hc : ConvexOn ℝ D u) (hD : closedBall (0 : E) R ⊆ D)
    (hbound : ∀ A ⊆ ball (0 : E) R, MeasurableSet A →
      c * ν A ≤ μ (slopeImage D u A) ∧ μ (slopeImage D u A) ≤ C * ν A) :
    ∀ A ⊆ ball (0 : E) R, MeasurableSet A →
      c * ν A ≤ μ (slopeImage (closedBall (0 : E) R) u A) ∧
      μ (slopeImage (closedBall (0 : E) R) u A) ≤ C * ν A := by
  intro A hA hm
  rw [slopeImage_closedBall_restrict hc hD hA]
  exact hbound A hA hm

/-- A local Alexandrov comparison persists after restriction to a closed ball. -/
theorem comparable_closedBall_restrict {μ : Measure E} {D : Set E} {u : E → ℝ}
    {R : ℝ} (hc : ConvexOn ℝ D u) (hR : 0 < R)
    (hD : closedBall (0 : E) R ⊆ D) (h : ComparableMA μ D u) :
    ComparableMA μ (closedBall (0 : E) R) u := by
  obtain ⟨c,C,r,hcpos,hcC,hr,hball,hbound⟩ := h
  refine ⟨c,C,min r R,hcpos,hcC,lt_min hr hR,?_,?_⟩
  · exact (ball_subset_ball (min_le_right _ _)).trans ball_subset_closedBall
  · intro A hA hm
    have hAr := hA.trans (ball_subset_ball (min_le_left r R))
    have hAR := hA.trans (ball_subset_ball (min_le_right r R))
    rw [slopeImage_closedBall_restrict hc hD hAR]
    exact hbound A hAr hm

end P21481
