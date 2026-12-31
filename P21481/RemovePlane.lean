import P21481.Restriction
open MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def removePlane (u : E → ℝ) (m : E) (b : ℝ) (x : E) := u x - (b + ⟪m,x⟫)

theorem remove_plane_convex {D : Set E} {u : E → ℝ}
    (hc : ConvexOn ℝ D u) (m : E) (b : ℝ) : ConvexOn ℝ D (removePlane u m b) := by
  refine ⟨hc.1,?_⟩
  intro x hx y hy a c ha hc' he
  have h := hc.2 hx hy ha hc' he
  simp only [removePlane,inner_add_right,real_inner_smul_right,smul_eq_mul] at h ⊢
  linarith [congrArg (fun t => t*b) he]

theorem remove_plane_mass [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] (D A : Set E) (u : E → ℝ) (m : E) (b : ℝ) :
    μ (slopeImage D (removePlane u m b) A) = μ (slopeImage D u A) := by
  have hs (x y : E) : y ∈ slopes D (removePlane u m b) x ↔ y+m ∈ slopes D u x := by
    constructor <;> intro h z hz <;> specialize h z hz <;>
      simp only [removePlane,inner_add_left,inner_sub_right] at * <;> linarith
  have he : slopeImage D (removePlane u m b) A = (fun y => y+m) ⁻¹' slopeImage D u A := by
    ext y
    simp only [slopeImage,mem_ofPred_eq,mem_preimage,hs]
  rw [he,measure_preimage_add_right]

end P21481
