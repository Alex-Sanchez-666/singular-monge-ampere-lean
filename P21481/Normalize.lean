import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import P21481.Local
import P21481.Regions
open MeasureTheory Metric
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def normalized (u : E → ℝ) (m x : E) : ℝ := u x - u 0 - ⟪m,x⟫

def slopeImage (D : Set E) (u : E → ℝ) (s : Set E) : Set E :=
  {y | ∃ x ∈ s, y ∈ slopes D u x}

variable {D : Set E} {u : E → ℝ} {m : E}

theorem normalized_zero (u : E → ℝ) (m : E) : normalized u m 0 = 0 := by
  simp [normalized]

theorem normalized_nonneg (hm : m ∈ slopes D u 0) :
    ∀ x ∈ D, 0 ≤ normalized u m x := by
  intro x hx
  have h := hm x hx
  rw [sub_zero] at h
  unfold normalized
  linarith

theorem normalized_convex (hc : ConvexOn ℝ D u) (m : E) :
    ConvexOn ℝ D (normalized u m) := by
  refine ⟨hc.1, ?_⟩
  intro x hx y hy a b ha hb hab
  have h := hc.2 hx hy ha hb hab
  simp only [normalized, inner_add_right, real_inner_smul_right, smul_eq_mul] at *
  nlinarith [congrArg (fun t : ℝ => t * u 0) hab]

theorem slope_normalized_iff (D : Set E) (u : E → ℝ) (m x y : E) :
    y ∈ slopes D (normalized u m) x ↔ y + m ∈ slopes D u x := by
  constructor <;> intro h z hz <;> specialize h z hz <;>
    simp only [normalized, inner_add_left, inner_sub_right] at * <;> linarith

theorem slopeImage_closedBall (D : Set E) (u : E → ℝ) (r : ℝ) :
    slopeImage D u (closedBall 0 r) = slopeRegion (slopes D u) r := by
  ext y
  simp [slopeImage, slopeRegion]

theorem slopeImage_normalized (D : Set E) (u : E → ℝ) (m : E) (s : Set E) :
    slopeImage D (normalized u m) s = (fun y => y + m) ⁻¹' slopeImage D u s := by
  ext y
  simp only [slopeImage, Set.mem_ofPred_eq, Set.mem_preimage, slope_normalized_iff]

theorem diameter_normalized (D : Set E) (u : E → ℝ) (m : E) (r : ℝ) :
    diam (slopeRegion (slopes D (normalized u m)) r) = diam (slopeRegion (slopes D u) r) := by
  rw [← slopeImage_closedBall, ← slopeImage_closedBall, slopeImage_normalized,
    ← (isometry_add_right m).diam_image]
  congr 1
  ext y
  exact ⟨by rintro ⟨x,hx,rfl⟩; exact hx, fun hy => ⟨y - m, by simpa using hy, sub_add_cancel y m⟩⟩

theorem mass_normalized [MeasurableSpace E] [BorelSpace E] (μ : Measure E)
    [μ.IsAddHaarMeasure] (D : Set E) (u : E → ℝ) (m : E) (s : Set E) :
    μ (slopeImage D (normalized u m) s) = μ (slopeImage D u s) := by
  rw [slopeImage_normalized, measure_preimage_add_right]

theorem derivative_normalized (h : HasFDerivAt (normalized u m) (0 : E →L[ℝ] ℝ) 0) :
    HasFDerivAt u (innerSL ℝ m) 0 := by
  have he : normalized u m + (fun _ : E => u 0) + ⇑(innerSL ℝ m) = u := by
    ext x
    simp only [Pi.add_apply, normalized, innerSL_apply_apply]
    ring
  simpa only [he, zero_add] using
    (h.add (hasFDerivAt_const (𝕜 := ℝ) (u 0) (0:E))).add (innerSL ℝ m).hasFDerivAt
end P21481
