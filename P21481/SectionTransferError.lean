import P21481.SectionScaledLimit
open MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {D A : Set E} {u f : E → ℝ} {x z p : E} {h r s R a b : ℝ}


theorem section_transfer_error {w : E → ℝ} {P : E →L[ℝ] E} {η δ : ℝ}
    (hp : p ∈ slopes D u x) (hx : x ∈ D) (hh : 0 < h)
    (he : ∀ y ∈ interiorCut D u x p h,
      |sectionTilt u p (u x - ⟪p,x⟫ + h) y - w y| ≤ δ/2*h)
    (hj : ‖fderiv ℝ (gradient w) x - P‖ ≤ η)
    (z : E) (hz : x+z ∈ interiorCut D u x p h)
    (ht : |w (x+z) - w x - ⟪gradient w x,z⟫ -
      ⟪fderiv ℝ (gradient w) x z,z⟫/2| ≤ η/2*‖z‖^2) :
    0 ≤ u (x+z) - u x - ⟪p,z⟫ ∧
    |u (x+z) - u x - ⟪p,z⟫ - ⟪gradient w x,z⟫ - ⟪P z,z⟫/2| ≤ η*‖z‖^2 + δ*h := by
  have hxS : x ∈ interiorCut D u x p h := ⟨hx,by simpa using hh⟩
  have h0 := abs_le.mp (he x hxS)
  have h1 := abs_le.mp (he (x+z) hz)
  have hd := (section_form_bound (fderiv ℝ (gradient w) x - P) z).trans
    (mul_le_mul_of_nonneg_right hj (sq_nonneg _))
  rw [sub_apply,inner_sub_left,abs_le] at hd
  have hg := (interiorCut_minimum hp h).2.2 (x+z)
  rw [add_sub_cancel_left] at hg
  have hs := hp (x+z) hz.1
  rw [add_sub_cancel_left] at hs
  rw [abs_le] at ht
  refine ⟨by linarith only [hs],?_⟩
  rw [abs_le]
  constructor <;> linarith only [hg,h0.1,h0.2,h1.1,h1.2,hd.1,hd.2,ht.1,ht.2]
end P21481
