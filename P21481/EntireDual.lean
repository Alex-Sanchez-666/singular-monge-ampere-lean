import P21481.GradientSlope
import P21481.Restriction
import P21481.Sections
open MeasureTheory Metric Set Filter Topology
open scoped RealInnerProductSpace ENNReal
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {u : E → ℝ} {v : ℝ}

noncomputable def entireDual (u : E → ℝ) (y : E) : ℝ :=
  ⨆ x : E, ⟪y,x⟫ - u x

theorem entireDual_lower {y : E} (hy : y ∈ sectionAt univ u v) (x : E) :
    ⟪y,x⟫ - u x ≤ entireDual u y := by
  apply le_ciSup _ x
  exact ⟨v,by rintro _ ⟨z,rfl⟩; exact hy z (mem_univ _)⟩

theorem entireDual_eq {x y : E} (hy : y ∈ slopes univ u x) :
    entireDual u y = ⟪y,x⟫ - u x := by
  have h : y ∈ sectionAt univ u (⟪y,x⟫ - u x) := by
    intro z hz
    have hi := hy z hz
    rw [inner_sub_right] at hi
    linarith
  exact le_antisymm (ciSup_le fun z => h z (mem_univ _)) (entireDual_lower h x)

theorem entireDual_convex (u : E → ℝ) (v : ℝ) :
    ConvexOn ℝ (sectionAt univ u v) (entireDual u) := by
  refine ⟨sectionAt_convex _ _ _,?_⟩
  intro y hy z hz a b ha hb hab
  apply ciSup_le
  intro x
  rw [inner_add_left,real_inner_smul_left,real_inner_smul_left,smul_eq_mul,smul_eq_mul]
  linarith [mul_le_mul_of_nonneg_left (entireDual_lower hy x) ha,
    mul_le_mul_of_nonneg_left (entireDual_lower hz x) hb,congrArg (fun c => c * u x) hab]

end P21481
