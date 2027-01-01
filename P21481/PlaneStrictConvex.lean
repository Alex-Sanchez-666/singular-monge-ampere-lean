import P21481.ContactDimension
import P21481.StrictSlopeOfProjectedMass
import P21481.SingletonPoint
open MeasureTheory Set Metric Filter Topology
open scoped RealInnerProductSpace ENNReal
namespace P21481
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {f : E → ℝ}


theorem plane_strict_convex (hc : ConvexOn ℝ univ f)
    (hu : ∀ {p x z : E}, p ∈ slopes univ f x → p ∈ slopes univ f z → z = x) :
    StrictConvexOn ℝ univ f := by
  refine ⟨convex_univ,?_⟩
  intro x _ z _ hne a b ha hb hab
  let v := a • x + b • z
  obtain ⟨p,hp⟩ := slopes_nonempty isOpen_univ hc (mem_univ v)
  have hx := hp x (mem_univ _)
  have hz := hp z (mem_univ _)
  have he : a * (f v + ⟪p,x-v⟫) + b * (f v + ⟪p,z-v⟫) = f v := by
    rw [inner_sub_right,inner_sub_right]
    have h1 : ⟪p,v⟫ = a*⟪p,x⟫ + b*⟪p,z⟫ := by
      rw [show v = a • x + b • z from rfl,inner_add_right,real_inner_smul_right,real_inner_smul_right]
    linarith only [h1,congrArg (fun t : ℝ => t*f v) hab,congrArg (fun t : ℝ => t*⟪p,v⟫) hab]
  change f v < a*f x + b*f z
  rcases hx.eq_or_lt with hx'|hx'
  · rcases hz.eq_or_lt with hz'|hz'
    · exact (hne (hu (slope_at_equal_support hp hz'.symm) (slope_at_equal_support hp hx'.symm))).elim
    rw [hx'] at he
    linarith only [he,mul_lt_mul_of_pos_left hz' hb]
  linarith only [he,mul_lt_mul_of_pos_left hx' ha,mul_le_mul_of_nonneg_left hz hb.le]

end
end P21481
