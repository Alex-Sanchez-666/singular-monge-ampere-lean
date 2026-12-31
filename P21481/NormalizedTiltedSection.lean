import P21481.NormalizeQuadraticSection
import P21481.QuadraticSublevelSandwich
open MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem normalized_tilted_section {x : E} {r a b h δ : ℝ} (hr : 0 < r)
    (ha : 0 < a) (hh : 0 < h) (hsmall : h ≤ a/8*r^2) (hd : δ ≤ h/8)
    {U W : E → ℝ} {T : E ≃ₗ[ℝ] E} {m : ℝ} (hm : 0 < m) {g : E} {z : ℝ}
    (hb : ∀ v, a*‖v‖^2 ≤ m/2*‖T v‖^2 ∧ m/2*‖T v‖^2 ≤ b*‖v‖^2)
    (hw : ∀ y ∈ ball x r, |removePlane W g z y - m/2*‖T (y-x)‖^2| ≤ (m/2*‖T (y-x)‖^2)/8)
    (hu : ∀ y ∈ ball x r, |U y - W y| ≤ δ) :
    let S := {y ∈ ball x r | removePlane U g (z+h) y < 0}
    closure S ⊆ closedBall x (r/2) ∧ (∀ y ∈ S, -(2*h) ≤ removePlane U g (z+h) y) ∧
    ∃ L : E ≃ₗ[ℝ] E,
      (∀ v, a*‖v‖^2 ≤ (3/4*h)*‖L v‖^2 ∧ (3/4*h)*‖L v‖^2 ≤ b*‖v‖^2) ∧
      ball (0:E) 1 ⊆ (fun y => L (y-x)) '' S ∧
      (fun y => L (y-x)) '' S ⊆ ball (0:E) (3/2) := by
  intro S
  let Q := fun y => m/2*‖T (y-x)‖^2
  have hq (y) : a*dist y x ^ 2 ≤ Q y := by rw [dist_eq_norm]; exact (hb _).1
  have he (y) (hy : y ∈ ball x r) : |removePlane U g z y - Q y| ≤ Q y / 8 + δ := by
    have h₁ := abs_le.mp (hw y hy)
    have h₂ := abs_le.mp (hu y hy)
    unfold Q removePlane
    unfold removePlane at h₁
    rw [abs_le]
    constructor <;> linarith [h₁.1,h₁.2,h₂.1,h₂.2]
  have hf (y) : removePlane U g (z+h) y = removePlane U g z y - h := by
    unfold removePlane
    ring
  have hs : S = {y ∈ ball x r | removePlane U g z y < h} := by
    ext y
    simp only [S,mem_ofPred_eq,hf,sub_neg]
  rw [hs]
  obtain ⟨hi,hcl,ho,hl⟩ := quadratic_sublevel_sandwich hr ha hh hsmall hd hq he
  obtain ⟨L,hL,hin,hout⟩ := normalize_quadratic_section hh x T hm hi ho
  exact ⟨hcl,fun y hy => by rw [hf]; exact hl y hy,L,fun v => by rw [hL]; exact hb v,hin,hout⟩

end P21481
