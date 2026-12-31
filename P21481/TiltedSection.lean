import P21481.QuadraticSectionGeometry
import P21481.RemovePlane
open MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem tilted_section {x₀ : E} {r a b c δ : ℝ} (hr : 0 < r)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hc' : c ≤ 1) (hsmall : b*c^2 ≤ a/32)
    (hd : δ ≤ a/16*r^2) {U W : E → ℝ} (m : E) (z : ℝ)
    (hw : ∀ x ∈ ball x₀ r, a*dist x x₀^2 ≤ removePlane W m z x ∧
      removePlane W m z x ≤ b*dist x x₀^2)
    (hu : ∀ x ∈ ball x₀ r, |U x - W x| ≤ δ) :
    let k := z + a/8*r^2
    let S := {x ∈ ball x₀ r | removePlane U m k x < 0}
    ball x₀ (c*r) ⊆ S ∧ closure S ⊆ closedBall x₀ (r/2) ∧
      ∀ x ∈ S, -(a/4*r^2) ≤ removePlane U m k x := by
  intro k S
  have hf (x) (hx : x ∈ ball x₀ r) :
      a*dist x x₀^2 - δ ≤ removePlane U m z x ∧ removePlane U m z x ≤ b*dist x x₀^2 + δ := by
    obtain ⟨hl,hh⟩ := hw x hx
    obtain ⟨hl',hh'⟩ := abs_le.mp (hu x hx)
    unfold removePlane at *
    constructor <;> linarith
  have he (x) : removePlane U m k x = removePlane U m z x - a/8*r^2 := by
    unfold removePlane k
    ring
  have hs : S = {x ∈ ball x₀ r | removePlane U m z x < a/8*r^2} := by
    ext x
    simp only [S,mem_ofPred_eq,he,sub_neg]
  rw [hs]
  obtain ⟨hi,ho,hl⟩ := quadratic_section_geometry hr ha hb hc hc' hsmall hd hf
  exact ⟨hi,ho,fun x hx => by rw [he]; exact hl x hx⟩

end P21481
