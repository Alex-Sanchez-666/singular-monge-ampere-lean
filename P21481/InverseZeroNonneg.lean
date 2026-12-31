import P21481.VarianceLemma
import P21481.AeDiffConvexInterior
open Metric Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ENNReal
namespace P21481
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

theorem inverse_zero_nonneg (C : E →ₗ[ℝ] E) (hp : ∀ v ≠ 0, 0 < ⟪C v,v⟫)
    (v : E) : 0 ≤ ⟪v,shiftedInverse C 0 v⟫ := by
  have hi : ∃ L : E →ₗ[ℝ] E, ∀ w, L (C w + (0:ℝ) • w) = w := by
    simpa only [zero_smul,add_zero] using positive_form_inverse C hp
  have hl : Function.LeftInverse hi.choose C := by
    intro w
    have h := hi.choose_spec w
    rw [zero_smul,add_zero] at h
    exact h
  obtain ⟨w,rfl⟩ := LinearMap.surjective_of_injective hl.injective v
  unfold shiftedInverse
  rw [dite_eq_left hi,hl w]
  by_cases hw : w = 0
  · simp [hw]
  exact (hp w hw).le

end P21481
