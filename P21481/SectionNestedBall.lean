import P21481.SectionChartAtMinimum
import P21481.InteriorCut
open MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {D A : Set E} {u f : E → ℝ} {x z p : E} {h r s R a b : ℝ}


theorem section_nested_ball (L : E ≃ₗ[ℝ] E) {θ : ℝ} (hθ : 0 < θ) (hθ' : θ ≤ 1)
    (hx : x ∈ interiorCut D u x p h) (hp : p ∈ slopes D u x)
    (hv : ConvexOn ℝ (interiorCut D u x p h) (sectionTilt u p (u x - ⟪p,x⟫ + h)))
    (hi : ball (0:E) r ⊆ cutChart L (-L x) '' interiorCut D u x p h) :
    ball (0:E) (θ*r) ⊆ cutChart L (-L x) '' interiorCut D u x p (h*θ) := by
  intro z hz
  rw [mem_ball_zero_iff] at hz
  have hz' : θ⁻¹ • z ∈ ball (0:E) r := by
    rw [mem_ball_zero_iff,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hθ)]
    exact (inv_mul_lt_iff₀ hθ).mpr hz
  obtain ⟨y,hy,he⟩ := hi hz'
  let w := (1-θ) • x + θ • y
  have hw : w ∈ interiorCut D u x p h :=
    hv.1 hx hy (sub_nonneg.mpr hθ') hθ.le (sub_add_cancel _ _)
  refine ⟨w,⟨hw.1,?_⟩,?_⟩
  · have hc := hv.2 hx hy (sub_nonneg.mpr hθ') hθ.le (sub_add_cancel _ _)
    simp only [smul_eq_mul] at hc
    have hg := (interiorCut_minimum hp h).2.2
    have hyh : u y - u x - ⟪p,y-x⟫ < h := hy.2
    rw [← hg w]
    unfold w
    linarith only [hc,mul_lt_mul_of_pos_left ((hg y).trans_lt hyh) hθ]
  change L y + -L x = θ⁻¹ • z at he
  change L w + -L x = z
  unfold w
  rw [map_add,map_smul,map_smul,sub_smul,one_smul]
  calc
    _ = θ • (L y + -L x) := by rw [smul_add,smul_neg]; abel
    _ = z := by rw [he,smul_inv_smul₀ hθ.ne']
end P21481
