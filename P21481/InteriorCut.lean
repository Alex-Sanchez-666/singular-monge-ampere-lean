import P21481.SectionNormalization
import P21481.SectionChartHolder
import P21481.SectionUniformVolume
open MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {D A : Set E} {u f : E → ℝ} {x z p : E} {h r s R a b : ℝ}


noncomputable def interiorCut (D : Set E) (u : E → ℝ) (x p : E) (h : ℝ) :=
  {y ∈ D | u y - u x - ⟪p,y-x⟫ < h}

omit [FiniteDimensional ℝ E] in
theorem interiorCut_minimum (hp : p ∈ slopes D u x) (h : ℝ) :
    let V := sectionTilt u p (u x - ⟪p,x⟫ + h)
    V x = -h ∧ (∀ y ∈ D, V x ≤ V y) ∧
      ∀ y : E, V y - V x = u y - u x - ⟪p,y-x⟫ := by
  intro V
  refine ⟨by unfold V sectionTilt; ring,?_,?_⟩
  · intro y hy
    have h' := hp y hy
    rw [inner_sub_right] at h'
    unfold V sectionTilt
    linarith
  intro y
  unfold V sectionTilt
  rw [inner_sub_right]
  ring

omit [FiniteDimensional ℝ E] in
theorem interiorCut_mono {l : ℝ} (hl : h ≤ l) :
    interiorCut D u x p h ⊆ interiorCut D u x p l :=
  fun _ hy => ⟨hy.1,hy.2.trans_le hl⟩
end P21481
