import P21481.SectionJohn
import Mathlib.Analysis.InnerProductSpace.Adjoint
open Set Metric
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem axis_lower_bound (L : E ≃ₗ[ℝ] E) {K : Set E} {c : E} {d w : ℝ}
    (ho : L ⁻¹' K ⊆ closedBall c d)
    (hw : ∀ e : E, ‖e‖ = 1 → ∀ b l : ℝ,
      (∀ y ∈ K, |⟪y,e⟫ - b| ≤ l) → w ≤ l)
    (e : E) (he : ‖e‖ = 1) :
    w ≤ d * ‖LinearMap.adjoint L.toLinearMap e‖ := by
  apply hw e he ⟪L c,e⟫
  intro y hy
  obtain ⟨z,rfl⟩ := L.surjective y
  have hz : ‖z-c‖ ≤ d := by
    simpa [mem_closedBall,dist_eq_norm] using ho (show z ∈ L ⁻¹' K from hy)
  rw [← inner_sub_left,← map_sub]
  change |⟪L.toLinearMap (z-c),e⟫| ≤ _
  rw [← LinearMap.adjoint_inner_right]
  exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hz (norm_nonneg _))
end P21481
