import P21481.VolumeFactor
open MeasureTheory Set
open scoped RealInnerProductSpace ENNReal
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem slope_image_translate (D A : Set E) (u : E → ℝ) (x : E) :
    slopeImage D u ((fun z => x + z) '' A) =
      slopeImage ((fun z => x + z) ⁻¹' D) (fun z => u (x + z)) A := by
  ext p
  constructor
  · rintro ⟨_,⟨z,hz,rfl⟩,hp⟩
    refine ⟨z,hz,?_⟩
    intro w hw
    simpa only [add_sub_add_left_eq_sub] using hp (x+w) hw
  rintro ⟨z,hz,hp⟩
  refine ⟨_,⟨z,hz,rfl⟩,?_⟩
  intro w hw
  have h := hp (w-x) (by change x+(w-x) ∈ D; rwa [add_comm x,sub_add_cancel])
  dsimp only at h
  rw [show x + (w-x) = w by abel,show w-x-z = w-(x+z) by abel] at h
  exact h

end P21481
