import P21481.AlexandrovInteriorHalf
import P21481.StrictInteriorTwo
import P21481.Support
import P21481.TiltSection
import Mathlib.Analysis.Calculus.ContDiff.RCLike
open MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {u ρ : E → ℝ} {D : Set E} {x z p : E} {r R : ℝ}

noncomputable def sectionTilt (u : E → ℝ) (p : E) (b : ℝ) (w : E) := u w - ⟪p,w⟫ - b

theorem sectionTilt_convex (hc : ConvexOn ℝ D u) (p : E) (b : ℝ) :
    ConvexOn ℝ D (sectionTilt u p b) := by
  refine ⟨hc.1,?_⟩
  intro y hy w hw s t hs ht he
  have h := hc.2 hy hw hs ht he
  simp only [sectionTilt,inner_add_right,real_inner_smul_right,smul_eq_mul] at *
  nlinarith [congrArg (fun a : ℝ => a*b) he]

theorem sectionTilt_strict (hc : StrictConvexOn ℝ D u) (hz : z ∈ D)
    (hp : p ∈ slopes D u z) {w : E} (hw : w ∈ D) (hne : z ≠ w) :
    u z - ⟪p,z⟫ < u w - ⟪p,w⟫ := by
  have hm := hc.1 hz hw (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num)
  have hs := hc.2 hz hw hne (by norm_num : (0:ℝ) < 1/2) (by norm_num : (0:ℝ) < 1/2)
    (by norm_num)
  have h := hp _ hm
  simp only [inner_sub_right,inner_add_right,real_inner_smul_right,smul_eq_mul] at h hs
  linarith

theorem sectionTilt_mass [MeasurableSpace E] [BorelSpace E] (μ : Measure E)
    [μ.IsAddHaarMeasure] (D A : Set E) (u : E → ℝ) (p : E) (b : ℝ) :
    μ (slopeImage D (sectionTilt u p b) A) = μ (slopeImage D u A) := by
  have he : slopeImage D (sectionTilt u p b) A = (fun y => y+p) ⁻¹' slopeImage D u A := by
    ext y
    constructor <;> rintro ⟨w,hw,h⟩ <;> refine ⟨w,hw,?_⟩ <;>
      intro v hv <;> specialize h v hv <;>
      simp only [sectionTilt,inner_add_left,inner_sub_right] at * <;> linarith
  rw [he,measure_preimage_add_right]

theorem sectionTilt_restore (p : E) (b : ℝ) (h : ContDiffAt ℝ 2 (sectionTilt u p b) z) :
    ContDiffAt ℝ 2 u z := by
  have he : u = fun w => sectionTilt u p b w + b + ⟪p,w⟫ := by
    funext w; unfold sectionTilt; ring
  rw [he]
  exact (h.add contDiffAt_const).add (contDiffAt_const.inner ℝ contDiffAt_id)

end P21481
