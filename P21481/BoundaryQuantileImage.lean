import P21481.ContourMap
import P21481.TangentImages
open Set Metric Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {X : Set E} {u : E → ℝ} {a b : ℝ}

variable {p n : E}

theorem boundary_quantile_image (h : RangeTopology u X) (hm : gradient u 0 ∈ frontier X) :
    gradient u '' ball (0:E) 1 = insert (gradient u 0) X := by
  have hi := quantile_inverse_on (h.2.2.2.2 hm).1
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    by_cases hn : x ∈ outerNormals X (gradient u 0)
    · have hx' : x ∈ ball (0:E) 1 ∩ outerNormals X (gradient u 0) := ⟨hx,hn⟩
      rw [← h.2.2.1] at hx'
      exact mem_insert_iff.mpr (.inl hx'.2)
    exact mem_insert_iff.mpr (.inr (hi.1 x ⟨hx,hn⟩).1)
  rw [mem_insert_iff]
  rintro (rfl|hy)
  · exact ⟨0,mem_ball_self one_pos,rfl⟩
  exact ⟨_,(hi.2 y hy).1.1,(hi.2 y hy).2⟩
end P21481
