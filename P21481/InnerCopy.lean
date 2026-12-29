import P21481.PolarInclusion
import P21481.Packing
open Set MeasureTheory Metric
open scoped RealInnerProductSpace Pointwise
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def innerCopy (e a : E) (S : Set E) : Set E :=
  (fun x => x + -((1/4:ℝ) • (e+a))) ⁻¹' ((1/2:ℝ) • S)

def polarPatch (S : Set E) (e a : E) (H : ℝ) : Set E :=
  {p | |⟪p,a-e⟫| ≤ H/4 ∧ ∀ z ∈ S, ⟪p,z-e⟫ ≤ H/4}

theorem polarPatch_closed (S : Set E) (e a : E) (H : ℝ) :
    IsClosed (polarPatch S e a H) := by
  have h : IsClosed {p : E | |⟪p,a-e⟫| ≤ H/4} :=
    isClosed_le (continuous_id.inner continuous_const).abs continuous_const
  have h' (z : E) : IsClosed {p : E | ⟪p,z-e⟫ ≤ H/4} :=
    isClosed_le (continuous_id.inner continuous_const) continuous_const
  convert h.inter (isClosed_biInter (fun z (_ : z ∈ S) => h' z)) using 1
  ext
  simp [polarPatch]

theorem innerCopy_repr {S : Set E} {e a x : E} (hx : x ∈ innerCopy e a S) :
    ∃ z ∈ S, x = (1/2:ℝ) • z + (1/4:ℝ) • (e+a) := by
  obtain ⟨z,hz,h⟩ := mem_smul_set.mp hx
  exact ⟨z,hz,by simp only [h,add_assoc,neg_add_cancel,add_zero]⟩

theorem innerCopy_subset {S : Set E} {e a : E} (hc : Convex ℝ S)
    (he : e ∈ S) (ha : a ∈ S) : innerCopy e a S ⊆ S := by
  intro x hx
  obtain ⟨z,hz,rfl⟩ := innerCopy_repr hx
  have hm := hc he ha (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  rw [← smul_add] at hm
  have hh := hc hz hm (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  rwa [smul_smul,show (1/2:ℝ)*(1/2)=1/4 by norm_num] at hh

/-- Secants at e, a and z bound both sides of the strip. -/
theorem innerCopy_slopes {D S : Set E} {w : E → ℝ} {e a : E} {H : ℝ}
    (hc : Convex ℝ S) (hd : S ⊆ D) (he : e ∈ S) (ha : a ∈ S)
    (hw : ∀ x ∈ S, -2*H ≤ w x ∧ w x ≤ 0) :
    (1/32:ℝ) • slopeImage D w (innerCopy e a S) ⊆ polarPatch S e a H := by
  rintro _ ⟨p,⟨x,hx,hp⟩,rfl⟩
  have hx' := innerCopy_subset hc he ha hx
  have hb (y : E) (hy : y ∈ S) : ⟪p,y⟫ - ⟪p,x⟫ ≤ 2*H := by
    have hs := hp y (hd hy)
    rw [inner_sub_right] at hs
    linarith [(hw x hx').1,(hw y hy).2]
  obtain ⟨z,hz,hxval⟩ := innerCopy_repr hx
  have hlin : ⟪p,x⟫ = (1/2:ℝ)*⟪p,z⟫ + (1/4:ℝ)*(⟪p,e⟫ + ⟪p,a⟫) := by
    rw [hxval,inner_add_right,real_inner_smul_right,real_inner_smul_right,inner_add_right]
  have h1 := hb e he
  have h2 := hb a ha
  have h3 := hb z hz
  constructor
  · rw [real_inner_smul_left,inner_sub_right,abs_le]
    constructor <;> linarith
  · intro y hy
    rw [real_inner_smul_left,inner_sub_right]
    linarith [hb y hy]
end P21481
